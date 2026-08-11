BEGIN {
  FS = OFS = "\t"
}

function add_unique(base, label, value,    item) {
  if (value == "") return base
  item = label "(" value ")"
  if (base == "") return item
  if (index(base, item) > 0) return base
  return base "; " item
}

function add_text(base, value,    item) {
  if (value == "") return base
  item = value
  if (base == "") return item
  if (index(base, item) > 0) return base
  return base " " item
}

FILENAME ~ /FORMAL_FILE_LEDGER.tsv$/ && FNR > 1 {
  f_read[$1] = $14
  f_route[$1] = $13
  f_status[$1] = $15
  next
}

FILENAME ~ /GEOMETRY_FILE_LEDGER.tsv$/ && FNR > 1 {
  g_read[$1] = $3
  g_route[$1] = $5
  g_result[$1] = $6
  g_gate[$1] = $7
  g_note[$1] = $8
  next
}

FILENAME ~ /GEOMETRY_DOC_LEDGER.tsv$/ && FNR > 1 {
  g_read[$1] = $3
  g_route[$1] = $5
  g_result[$1] = $7
  g_gate[$1] = $8
  g_note[$1] = $11
  next
}

FILENAME ~ /ANALYTIC_FILE_LEDGER.tsv$/ && FNR > 1 {
  a_read[$1] = $4
  a_route[$1] = $5
  a_result[$1] = $7
  a_gate[$1] = $8
  a_obstruction[$1] = $9
  a_relevance[$1] = $10
  next
}

FILENAME ~ /ANALYTIC_DOC_LEDGER.tsv$/ && FNR > 1 {
  a_read[$1] = $4
  a_route[$1] = $5
  a_result[$1] = $7
  a_gate[$1] = $8
  a_obstruction[$1] = $8
  a_relevance[$1] = $9
  next
}

FILENAME ~ /MASTER_FILE_LEDGER.tsv$/ {
  if (FNR == 1) {
    print $0
    next
  }

  path = $1
  kind = $2
  reviewer = $3

  read_status = ""
  read_status = add_unique(read_status, "formal", f_read[path])
  read_status = add_unique(read_status, "geometry", g_read[path])
  read_status = add_unique(read_status, "analytic", a_read[path])
  if (read_status == "") read_status = "coverage_error"
  else read_status = "read_complete: " read_status

  route = a_route[path]
  if (route == "") route = g_route[path]
  else if (g_route[path] != "" && g_route[path] != route)
    route = route " | geometry: " g_route[path]
  if (route == "") route = f_route[path]

  strongest = a_result[path]
  if (strongest == "") strongest = g_result[path]
  else if (g_result[path] != "" && g_result[path] != strongest)
    strongest = strongest " Geometry-facing result: " g_result[path]
  if (strongest == "") strongest = "No standalone theorem result; inventory/support artifact."

  gate = a_gate[path]
  if (gate == "") gate = g_gate[path]
  else if (g_gate[path] != "" && g_gate[path] != gate)
    gate = gate " Geometry-facing gate: " g_gate[path]
  if (gate == "") gate = "None recorded for this support artifact."

  obstruction = a_obstruction[path]
  obstruction = add_text(obstruction, g_note[path])
  if (obstruction == "") obstruction = "None recorded."

  relevance = a_relevance[path]
  if (f_status[path] != "")
    relevance = add_text(relevance, "Formal classification: " f_status[path] ".")
  if (relevance == "") relevance = "Indirect/supporting only."

  print path, kind, reviewer, read_status, route, strongest, gate, obstruction, relevance
}
