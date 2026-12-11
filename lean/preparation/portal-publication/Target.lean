import Mathlib

def wishpool_target_prop : Prop := by
  classical
  let step (direction : Fin 4) : ℤ × ℤ :=
    if direction = 0 then (1, 0)
    else if direction = 1 then (-1, 0)
    else if direction = 2 then (0, 1)
    else (0, -1)
  let position (start : ℤ × ℤ) (n : ℕ) (word : Fin n → Fin 4) (j : ℕ) : ℤ × ℤ :=
    start + ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < j)).sum
      (fun i => step (word i))
  let rectangle (a b : ℕ) : Finset (ℤ × ℤ) :=
    ((Finset.range a).product (Finset.range b)).image
      (fun p => ((p.1 : ℤ), (p.2 : ℤ)))
  let exitProb (cluster : Finset (ℤ × ℤ)) (start : ℤ × ℤ) (n : ℕ) : ℝ :=
    (((Finset.univ : Finset (Fin n → Fin 4)).filter (fun word =>
      (∀ j : Fin n, position start n word j.val ∈ cluster) ∧
        position start n word n ∉ cluster)).card : ℝ) / (4 : ℝ) ^ n
  let meanExit (cluster : Finset (ℤ × ℤ)) : ℝ :=
    (cluster.sum (fun start => tsum (fun n : ℕ => (n : ℝ) * exitProb cluster start n))) /
      (cluster.card : ℝ)
  let angle (length index : ℕ) : ℝ :=
    Real.pi * ((index : ℝ) + 1) / ((length : ℝ) + 1)
  let sineSum (length index : ℕ) : ℝ :=
    (Finset.range length).sum (fun x => Real.sin (((x : ℝ) + 1) * angle length index))
  let formula (a b : ℕ) : ℝ :=
    (4 / ((a : ℝ) * (b : ℝ) * ((a : ℝ) + 1) * ((b : ℝ) + 1))) *
      ((Finset.range a).sum (fun k =>
        (Finset.range b).sum (fun l =>
          (sineSum a k ^ 2 * sineSum b l ^ 2) /
            (1 - (Real.cos (angle a k) + Real.cos (angle b l)) / 2))))
  exact ∀ a b : ℕ, 0 < a → 0 < b → meanExit (rectangle a b) = formula a b
