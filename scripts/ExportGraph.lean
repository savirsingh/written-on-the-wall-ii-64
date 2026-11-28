import WowWitness

/-- Export the labeled witness in graph6 order, visiting (i,j) with i < j
    column by column. Its 66 adjacency bits fill eleven six-bit words. -/
def main : IO Unit := do
  let mut encoded := String.singleton (Char.ofNat (63 + 12))
  let mut word := 0
  let mut used := 0
  for j in List.finRange 12 do
    for i in List.finRange 12 do
      if i < j then
        word := 2 * word + (if WowWitness.graph i j then 1 else 0)
        used := used + 1
        if used == 6 then
          encoded := encoded.push (Char.ofNat (63 + word))
          word := 0
          used := 0
  IO.println encoded
