import DeepRoots.Table

/- Export the proposed table for comparison with an independent finite calculation.
This program is not part of the proof. The theorem exact_mass checks the integers. -/

def main : IO Unit := do
  let bits := [false, true]
  for a in bits do
    for b in bits do
      for c in bits do
        for d in bits do
          for e in bits do
            let word := s!"{a.toNat}{b.toNat}{c.toNat}{d.toNat}{e.toNat}"
            IO.println s!"{word} {DeepRoots.units (a, b, c, d, e)}"
