/*
 * Exact saturated reverse-carry graph for stopped CAP first-passage codes.
 *
 * The state is (left class, right class, exact rank-four carry, diverged).
 * Starting at (F0,F0,0,false), reverse extension uses
 *
 *   parentCarry = d(leftEdge) - d(rightEdge) + eta * childCarry.
 *
 * Every non-root state is stopped when either class is F0.  Parents are
 * retained only in the explicit integral box
 *
 *   |a|,|c| <= 160,  |b|,|d| <= 40.
 *
 * A divergent state with equal classes and zero carry is exactly an equal
 * stopped code with two different typed paths.  Saturation without such a
 * state is the finite certificate consumed by the Lean soundness theorem in
 * CAPFWindowFirstPassageCarryCertificate.lean.
 */

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_set>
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

static Coeff subtract(const Coeff &x, const Coeff &y) {
  Coeff z{};
  for (std::size_t i = 0; i < 4; ++i) {
    z[i] = checked(static_cast<__int128>(x[i]) - y[i]);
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

static bool in_box(const Coeff &x) {
  return x[0] >= -160 && x[0] <= 160 &&
         x[1] >= -40 && x[1] <= 40 &&
         x[2] >= -160 && x[2] <= 160 &&
         x[3] >= -40 && x[3] <= 40;
}

static bool is_zero(const Coeff &x) {
  return x == Coeff{0, 0, 0, 0};
}

struct Edge {
  std::uint16_t id;
  std::uint8_t source;
  std::uint8_t target;
  Coeff digit;
};

struct State {
  std::uint8_t left;
  std::uint8_t right;
  Coeff carry;
  bool diverged;

  bool operator==(const State &other) const noexcept {
    return left == other.left && right == other.right &&
           carry == other.carry && diverged == other.diverged;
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

struct StateHash {
  std::size_t operator()(const State &state) const noexcept {
    std::uint64_t h = mix(state.left +
                          31 * static_cast<std::uint64_t>(state.right) +
                          0x9e3779b97f4a7c15ULL);
    for (const auto coordinate : state.carry) {
      h ^= mix(static_cast<std::uint64_t>(coordinate) +
               0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
    }
    h ^= mix(static_cast<std::uint64_t>(state.diverged) + h);
    return static_cast<std::size_t>(h);
  }
};

static std::string coefficient_string(const Coeff &x) {
  return "[" + std::to_string(x[0]) + "," + std::to_string(x[1]) +
         "," + std::to_string(x[2]) + "," + std::to_string(x[3]) + "]";
}

int main() {
  try {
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
              mul_xi_pow(base_digit[kind][slot], orientation),
          };
          edges.push_back(edge);
          outgoing[source].push_back(edge);
        }
      }
    }

    constexpr std::uint8_t f0 = 18;
    const State root{f0, f0, {0, 0, 0, 0}, false};

    std::unordered_set<State, StateHash> reached;
    std::unordered_set<State, StateHash> frontier;
    reached.reserve(250000);
    frontier.reserve(250000);
    reached.insert(root);
    frontier.insert(root);

    std::size_t round = 0;
    bool bad = false;
    State bad_state{};
    while (!frontier.empty()) {
      std::unordered_set<State, StateHash> next;
      next.reserve(frontier.size() * 4 + 1);
      for (const State &child : frontier) {
        // The root is the only F0-containing state that may be extended.
        if (!(child == root) && (child.left == f0 || child.right == f0)) {
          continue;
        }
        const Coeff inflated = inflate(child.carry);
        for (const Edge &left_edge : outgoing[child.left]) {
          for (const Edge &right_edge : outgoing[child.right]) {
            const Coeff parent_carry = add(
                subtract(left_edge.digit, right_edge.digit), inflated);
            if (!in_box(parent_carry)) continue;
            const State parent{
                left_edge.target,
                right_edge.target,
                parent_carry,
                child.diverged || left_edge.id != right_edge.id,
            };
            if (parent.diverged && parent.left == parent.right &&
                is_zero(parent.carry)) {
              bad = true;
              bad_state = parent;
            }
            if (reached.insert(parent).second) next.insert(parent);
          }
        }
      }
      ++round;
      std::cout << "{\"round\":" << round
                << ",\"newStates\":" << next.size()
                << ",\"totalStates\":" << reached.size()
                << ",\"badZeroReturn\":" << (bad ? "true" : "false")
                << "}" << std::endl;
      if (bad) {
        std::cout << "{\"collision\":true,\"left\":"
                  << static_cast<int>(bad_state.left)
                  << ",\"right\":" << static_cast<int>(bad_state.right)
                  << ",\"carry\":" << coefficient_string(bad_state.carry)
                  << "}" << std::endl;
        return 2;
      }
      frontier = std::move(next);
    }

    std::cout << "{\"saturated\":true,\"rounds\":" << round
              << ",\"states\":" << reached.size()
              << ",\"collision\":false}" << std::endl;
    return 0;
  } catch (const std::exception &error) {
    std::cerr << "error: " << error.what() << std::endl;
    return 1;
  }
}
