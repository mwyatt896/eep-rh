/*
 * Compact exact stopped-CAP code-collision diagnostic.
 *
 * This is the memory-efficient counterpart of cap_first_passage_code_dp.mjs.
 * Coordinates are signed 64-bit integers and every arithmetic operation is
 * first performed in signed 128-bit arithmetic with an explicit range check.
 * Thus every reported depth is exact; overflow terminates the run rather than
 * silently changing the algebra.
 *
 * Build and run from formal/eep_rh:
 *   c++ -O3 -std=c++20 scripts/cap_first_passage_code_dp.cpp \
 *     -o /tmp/cap_first_passage_code_dp
 *   /tmp/cap_first_passage_code_dp 10
 */

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using Coeff = std::array<std::int64_t, 4>;

static std::int64_t checked(__int128 value) {
  if (value < std::numeric_limits<std::int64_t>::min() ||
      value > std::numeric_limits<std::int64_t>::max()) {
    throw std::overflow_error("CAP coefficient exceeded signed 64-bit range");
  }
  return static_cast<std::int64_t>(value);
}

static Coeff add(const Coeff &x, const Coeff &y) {
  Coeff z{};
  for (std::size_t i = 0; i < 4; ++i) {
    z[i] = checked(static_cast<__int128>(x[i]) + y[i]);
  }
  return z;
}

static Coeff inflate(const Coeff &x) {
  return {
      checked(-static_cast<__int128>(x[1])),
      checked(static_cast<__int128>(x[0]) + 3 * static_cast<__int128>(x[1])),
      checked(-static_cast<__int128>(x[3])),
      checked(static_cast<__int128>(x[2]) + 3 * static_cast<__int128>(x[3])),
  };
}

static Coeff mul_xi(const Coeff &x) {
  return {
      checked(-static_cast<__int128>(x[2])),
      checked(-static_cast<__int128>(x[3])),
      checked(static_cast<__int128>(x[0]) + x[2]),
      checked(static_cast<__int128>(x[1]) + x[3]),
  };
}

static Coeff mul_xi_pow(Coeff x, int exponent) {
  for (int i = 0; i < exponent; ++i) x = mul_xi(x);
  return x;
}

static Coeff cap_q(int a, int b, int c, int d) {
  const int first = a + c - b - d;
  const int second = b + d;
  if (first % 2 != 0 || second % 2 != 0) {
    throw std::logic_error("nonintegral source Q coefficient");
  }
  return {first / 2, second / 2, b - a, -b};
}

struct Edge {
  std::uint16_t id;
  std::uint8_t source;
  std::uint8_t target;
  std::uint8_t slot;
  Coeff digit;
};

struct Key {
  std::uint8_t initial;
  Coeff coefficient;

  bool operator==(const Key &other) const noexcept {
    return initial == other.initial && coefficient == other.coefficient;
  }
};

static std::uint64_t mix(std::uint64_t x) noexcept {
  x ^= x >> 30;
  x *= 0xbf58476d1ce4e5b9ULL;
  x ^= x >> 27;
  x *= 0x94d049bb133111ebULL;
  x ^= x >> 31;
  return x;
}

struct KeyHash {
  std::size_t operator()(const Key &key) const noexcept {
    std::uint64_t h = mix(key.initial + 0x9e3779b97f4a7c15ULL);
    for (const auto coordinate : key.coefficient) {
      h ^= mix(static_cast<std::uint64_t>(coordinate) +
               0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
    }
    return static_cast<std::size_t>(h);
  }
};

static std::string coefficient_string(const Coeff &x) {
  return "[\"" + std::to_string(x[0]) + "\",\"" +
         std::to_string(x[1]) + "\",\"" + std::to_string(x[2]) +
         "\",\"" + std::to_string(x[3]) + "\"]";
}

static std::string unsigned_128_string(unsigned __int128 value) {
  if (value == 0) return "0";
  std::string result;
  while (value > 0) {
    result.push_back(static_cast<char>('0' + value % 10));
    value /= 10;
  }
  std::reverse(result.begin(), result.end());
  return result;
}

int main(int argc, char **argv) {
  try {
    const int maximum_depth = argc >= 2 ? std::stoi(argv[1]) : 9;
    if (maximum_depth < 1) throw std::invalid_argument("depth must be positive");

    const std::array<std::vector<int>, 4> child_kind = {{
        {0, 0, 0, 1, 2, 3, 2, 3, 2, 3},
        {0},
        {3, 0, 2, 0, 3},
        {3, 0, 2, 0, 3, 3},
    }};
    const std::array<std::vector<int>, 4> relative_orientation = {{
        {0, 0, 4, 5, 0, 0, 2, 2, 1, 4},
        {0},
        {5, 5, 1, 0, 2},
        {5, 5, 1, 0, 0, 2},
    }};
    const std::array<std::vector<Coeff>, 4> base_digit = {{
        {cap_q(1, 3, -3, -3), cap_q(0, 0, 0, 0),
         cap_q(1, 1, -3, -9), cap_q(1, -1, -3, -3),
         cap_q(0, -1, -6, -9), cap_q(2, 2, -6, -6),
         cap_q(3, 4, -3, -6), cap_q(2, 1, 0, -3),
         cap_q(-1, -4, -3, -6), cap_q(-1, 0, -3, -6)},
        {cap_q(1, 4, 3, 6)},
        {cap_q(1, 3, -3, -3), cap_q(2, 5, 0, -3),
         cap_q(3, 4, -3, -6), cap_q(4, 8, 0, 0),
         cap_q(6, 9, 0, -3)},
        {cap_q(1, 3, -3, -3), cap_q(2, 5, 0, -3),
         cap_q(3, 4, -3, -6), cap_q(4, 8, 0, 0),
         cap_q(5, 7, -3, -3), cap_q(6, 9, 0, -3)},
    }};

    std::vector<Edge> edges;
    std::array<std::vector<Edge>, 24> outgoing;
    for (int kind = 0; kind < 4; ++kind) {
      for (int orientation = 0; orientation < 6; ++orientation) {
        const auto source = static_cast<std::uint8_t>(6 * kind + orientation);
        for (std::size_t slot = 0; slot < child_kind[kind].size(); ++slot) {
          const int target_orientation =
              (orientation + relative_orientation[kind][slot]) % 6;
          const auto target = static_cast<std::uint8_t>(
              6 * child_kind[kind][slot] + target_orientation);
          Edge edge{
              static_cast<std::uint16_t>(edges.size()), source, target,
              static_cast<std::uint8_t>(slot),
              mul_xi_pow(base_digit[kind][slot], orientation),
          };
          edges.push_back(edge);
          outgoing[source].push_back(edge);
        }
      }
    }

    constexpr std::uint8_t f0 = 18;
    std::array<unsigned __int128, 24> raw_counts{};
    std::unordered_map<Key, std::uint16_t, KeyHash> states;
    states.max_load_factor(0.8f);
    states.reserve(outgoing[f0].size());
    for (const auto &edge : outgoing[f0]) {
      ++raw_counts[edge.target];
      const Key key{edge.target, edge.digit};
      const auto [position, inserted] = states.emplace(key, edge.id);
      if (!inserted && position->second != edge.id) {
        std::cout << "{\"depth\":1,\"collision\":true}" << std::endl;
        return 2;
      }
    }

    std::cout << "{\"diagnostic\":\"compact exact CAP stopped code DP\","
              << "\"capEdges\":" << edges.size() << ",\"maximumDepth\":"
              << maximum_depth << "}" << std::endl;

    for (int depth = 1; depth <= maximum_depth; ++depth) {
      unsigned __int128 raw_total = 0;
      for (const auto count : raw_counts) raw_total += count;
      std::cout << "{\"depth\":" << depth << ",\"quotientStates\":"
                << states.size() << ",\"rawPassageWords\":\""
                << unsigned_128_string(raw_total)
                << "\",\"allCodesDistinct\":"
                << (raw_total == states.size() ? "true" : "false")
                << ",\"collision\":false}" << std::endl;
      if (depth == maximum_depth) break;

      std::array<unsigned __int128, 24> next_raw_counts{};
      for (std::size_t initial = 0; initial < raw_counts.size(); ++initial) {
        if (initial == f0) continue;
        for (const auto &edge : outgoing[initial]) {
          next_raw_counts[edge.target] += raw_counts[initial];
        }
      }
      std::unordered_map<Key, std::uint16_t, KeyHash> next;
      next.max_load_factor(0.8f);
      // The observed branching factor is below seven.  Reserving five times
      // the prior depth balances rehashing against peak memory.
      if (states.size() <= std::numeric_limits<std::size_t>::max() / 5) {
        next.reserve(states.size() * 5);
      }
      for (const auto &[tail, old_head] : states) {
        (void)old_head;
        if (tail.initial == f0) continue;
        const Coeff inflated = inflate(tail.coefficient);
        for (const auto &edge : outgoing[tail.initial]) {
          const Key key{edge.target, add(edge.digit, inflated)};
          const auto [position, inserted] = next.emplace(key, edge.id);
          if (!inserted && position->second != edge.id) {
            std::cout << "{\"depth\":" << (depth + 1)
                      << ",\"collision\":true,\"initial\":"
                      << static_cast<int>(key.initial)
                      << ",\"coefficient\":"
                      << coefficient_string(key.coefficient)
                      << ",\"leftFirstEdge\":" << position->second
                      << ",\"rightFirstEdge\":" << edge.id << "}"
                      << std::endl;
            return 2;
          }
        }
      }
      states = std::move(next);
      raw_counts = next_raw_counts;
    }
    return 0;
  } catch (const std::exception &error) {
    std::cerr << "error: " << error.what() << std::endl;
    return 1;
  }
}
