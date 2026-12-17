import Target
open Finset
open scoped Classical
noncomputable def rnstep (direction : Fin 4) : ℤ × ℤ :=
    if direction = 0 then (1, 0)
    else if direction = 1 then (-1, 0)
    else if direction = 2 then (0, 1)
    else (0, -1)
noncomputable def rnposition (start : ℤ × ℤ) (n : ℕ) (word : Fin n → Fin 4) (j : ℕ) : ℤ × ℤ :=
    start + ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < j)).sum
      (fun i => rnstep (word i))
noncomputable def rnrectangle (a b : ℕ) : Finset (ℤ × ℤ) :=
    (Finset.range a ×ˢ Finset.range b).image
      (fun p => ((p.1 : ℤ), (p.2 : ℤ)))
noncomputable def rnexitProb (cluster : Finset (ℤ × ℤ)) (start : ℤ × ℤ) (n : ℕ) : ℝ :=
    (((Finset.univ : Finset (Fin n → Fin 4)).filter (fun word =>
      (∀ j : Fin n, rnposition start n word j.val ∈ cluster) ∧
        rnposition start n word n ∉ cluster)).card : ℝ) / (4 : ℝ) ^ n
noncomputable def rnmeanExit (cluster : Finset (ℤ × ℤ)) : ℝ :=
    (cluster.sum (fun start => tsum (fun n : ℕ => (n : ℝ) * rnexitProb cluster start n))) /
      (cluster.card : ℝ)
noncomputable def rnangle (length index : ℕ) : ℝ :=
    Real.pi * ((index : ℝ) + 1) / ((length : ℝ) + 1)
noncomputable def rnsineSum (length index : ℕ) : ℝ :=
    (Finset.range length).sum (fun x => Real.sin (((x : ℝ) + 1) * rnangle length index))
noncomputable def rnformula (a b : ℕ) : ℝ :=
    (4 / ((a : ℝ) * (b : ℝ) * ((a : ℝ) + 1) * ((b : ℝ) + 1))) *
      ((Finset.range a).sum (fun k =>
        (Finset.range b).sum (fun l =>
          (rnsineSum a k ^ 2 * rnsineSum b l ^ 2) /
            (1 - (Real.cos (rnangle a k) + Real.cos (rnangle b l)) / 2))))

lemma rnShift (s : ℤ × ℤ) {n : ℕ} (w : Fin (n+1) → Fin 4) (j : ℕ) :
    rnposition s (n+1) w (j+1) =
    rnposition (s + rnstep (w 0)) n (fun i => w i.succ) j := by
  unfold rnposition
  simp only [sum_filter]
  rw [Fin.sum_univ_succ]
  simp [add_assoc]

abbrev rnGood (A : Finset (ℤ × ℤ)) (s : ℤ × ℤ) (n : ℕ) (w : Fin n → Fin 4) :=
  (∀ j : Fin n, rnposition s n w j.val ∈ A) ∧ rnposition s n w n ∉ A

lemma rnFirst (A : Finset (ℤ × ℤ)) (s : ℤ × ℤ) (n : ℕ) (w : Fin (n+1) → Fin 4) :
    rnGood A s (n+1) w ↔ s ∈ A ∧ rnGood A (s + rnstep (w 0)) n (fun i => w i.succ) := by
  unfold rnGood
  rw [Fin.forall_fin_succ,rnShift]
  have hz : rnposition s (n+1) w 0 = s := by simp [rnposition]
  simp only [Fin.val_zero,hz,Fin.val_succ,rnShift,and_assoc]

lemma rnProb (A : Finset (ℤ × ℤ)) (s : ℤ × ℤ) (n : ℕ) :
    rnexitProb A s n =
      (∑ w : Fin n → Fin 4, if rnGood A s n w then (1:ℝ) else 0) / 4^n := by
  unfold rnexitProb
  rw [← sum_filter]
  simp [rnGood]

lemma rnRec (A : Finset (ℤ × ℤ)) (s : ℤ × ℤ) (n : ℕ) :
    rnexitProb A s (n+1) = if s ∈ A then
      (∑ i : Fin 4, rnexitProb A (s + rnstep i) n) / 4 else 0 := by
  simp_rw [rnProb]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 4)), Fintype.sum_prod_type]
  by_cases hs : s ∈ A
  · simp only [rnFirst,hs,true_and,ite_true,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    rw [← sum_div,pow_succ,div_mul_eq_div_div]
  · simp [rnFirst,hs]


open Real

lemma rnAngle {a k : ℕ} (hk : k < a) : 0 < rnangle a k ∧ rnangle a k < π := by
  unfold rnangle
  constructor
  · positivity
  rw [div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.succ_lt_succ hk) pi_pos

lemma rnEnd (a k : ℕ) : sin (((a:ℝ)+1)*rnangle a k) = 0 := by
  have h : ((a:ℝ)+1)*rnangle a k = ((k+1:ℕ):ℝ)*π := by
    unfold rnangle
    push_cast
    field_simp
  rw [h,Real.sin_nat_mul_pi]

lemma rnTel (a : ℕ) (x y : ℝ) :
    2*(cos x - cos y) * (∑ i ∈ range a, sin (((i:ℝ)+1)*x)*sin (((i:ℝ)+1)*y)) =
    sin (((a:ℝ)+1)*x)*sin (a*y) - sin (a*x)*sin (((a:ℝ)+1)*y) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    have aux (t : ℝ) : sin ((((a:ℝ)+1)+1)*t) =
        2*cos t*sin (((a:ℝ)+1)*t) - sin ((a:ℝ)*t) := by
      nth_rw 1 [add_mul]
      rw [one_mul, Real.sin_add]
      have e := Real.sin_sub (((a:ℝ)+1)*t) t
      rw [show ((a:ℝ)+1)*t - t = (a:ℝ)*t by ring] at e
      rw [e]
      ring
    rw [aux,aux]
    ring

lemma rnDouble (x : ℝ) : cos (2*x) = 1 - 2*sin x ^ 2 := by
  rw [Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq x]

lemma rnDiag (a : ℕ) (x : ℝ) :
    4*sin x * (∑ i ∈ range a, sin (((i:ℝ)+1)*x)*sin (((i:ℝ)+1)*x)) =
    (2*(a:ℝ)+1)*sin x - sin ((2*(a:ℝ)+1)*x) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    rw [show (2*(a:ℝ)+1)*x = 2*((a+1)*x)-x by ring,
      show (2*((a:ℝ)+1)+1)*x = 2*((a+1)*x)+x by ring,
      Real.sin_sub, Real.sin_add, rnDouble]
    ring

lemma rnOrth {a k l : ℕ} (hk : k < a) (hl : l < a) :
    ∑ i ∈ range a, sin (((i:ℝ)+1)*rnangle a k)*sin (((i:ℝ)+1)*rnangle a l) =
    if k = l then ((a:ℝ)+1)/2 else 0 := by
  split_ifs with he
  · subst l
    have hd := rnDiag a (rnangle a k)
    rw [show (2*(a:ℝ)+1)*rnangle a k = 2*(((a:ℝ)+1)*rnangle a k) - rnangle a k by ring,
      Real.sin_sub,Real.sin_two_mul, rnDouble,rnEnd] at hd
    apply mul_left_cancel₀ (show 4*sin (rnangle a k) ≠ 0 from
      (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi (rnAngle hk).1 (rnAngle hk).2)).ne')
    rw [hd]
    ring
  · have hd := rnTel a (rnangle a k) (rnangle a l)
    rw [rnEnd,rnEnd,zero_mul,mul_zero,sub_zero] at hd
    have hn : cos (rnangle a k) ≠ cos (rnangle a l) := by
      intro h
      have e := Real.strictAntiOn_cos.injOn
        (Set.mem_Icc.mpr ⟨(rnAngle hk).1.le,(rnAngle hk).2.le⟩)
        (Set.mem_Icc.mpr ⟨(rnAngle hl).1.le,(rnAngle hl).2.le⟩) h
      unfold rnangle at e
      have h' := mul_left_cancel₀ Real.pi_pos.ne' ((div_left_inj' (by positivity : (a:ℝ)+1 ≠ 0)).mp e)
      exact he (by exact_mod_cast add_right_cancel h')
    exact (mul_eq_zero.mp hd).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hn))

noncomputable def rnS (a k : ℕ) (x : ℤ) : ℝ :=
  if 0 ≤ x ∧ x < (a:ℤ) then sin (((x:ℝ)+1)*rnangle a k) else 0

lemma rnSstep (a k : ℕ) (x : ℤ) (hx : 0 ≤ x ∧ x < (a:ℤ)) :
    rnS a k (x+1) + rnS a k (x-1) = 2*cos (rnangle a k)*rnS a k x := by
  have hp : rnS a k (x+1) = sin (((x:ℝ)+1)*rnangle a k + rnangle a k) := by
    by_cases h : x+1 < (a:ℤ)
    · rw [rnS,ite_eq_left ⟨by omega,h⟩]
      push_cast
      ring_nf
    have he : x+1 = (a:ℤ) := by omega
    rw [rnS,ite_eq_right (by omega)]
    have ht : (x:ℝ)+1 = (a:ℝ) := by exact_mod_cast he
    rw [ht, show (a:ℝ)*rnangle a k + rnangle a k = ((a:ℝ)+1)*rnangle a k by ring, rnEnd]
  have hm : rnS a k (x-1) = sin (((x:ℝ)+1)*rnangle a k - rnangle a k) := by
    by_cases h : 0 ≤ x-1
    · rw [rnS,ite_eq_left ⟨h,by omega⟩]
      push_cast
      ring_nf
    have he : x = 0 := by omega
    subst x
    norm_num [rnS]
  rw [hp,hm,rnS,ite_eq_left hx,Real.sin_add, Real.sin_sub]
  ring

lemma rnMem (a b : ℕ) (s : ℤ × ℤ) :
    s ∈ rnrectangle a b ↔ (0 ≤ s.1 ∧ s.1 < (a:ℤ)) ∧ (0 ≤ s.2 ∧ s.2 < (b:ℤ)) := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    have h3 : x < a := mem_range.mp h1
    have h4 : y < b := mem_range.mp h2
    dsimp
    omega
  · intro h
    exact mem_image.mpr ⟨(s.1.toNat,s.2.toNat), mem_product.mpr
      ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩,
      Prod.ext (by dsimp; omega) (by dsimp; omega)⟩

noncomputable def rnPhi (a b k l : ℕ) (s : ℤ × ℤ) :=
  rnS a k s.1 * rnS b l s.2
noncomputable def rnLam (a b k l : ℕ) :=
  (cos (rnangle a k) + cos (rnangle b l)) / 2

lemma rnEigen (a b k l : ℕ) (s : ℤ × ℤ) (hs : s ∈ rnrectangle a b) :
    (∑ i : Fin 4, rnPhi a b k l (s + rnstep i))/4 =
      rnLam a b k l * rnPhi a b k l s := by
  obtain ⟨hx,hy⟩ := (rnMem a b s).mp hs
  have h1 := congrArg (fun t => t * rnS b l s.2) (rnSstep a k s.1 hx)
  have h2 := congrArg (fun t => rnS a k s.1 * t) (rnSstep b l s.2 hy)
  norm_num [Fin.sum_univ_succ,rnstep,rnPhi,rnLam,sub_eq_add_neg]
  simp only [sub_eq_add_neg] at h1 h2
  linarith

lemma rnSwap (x i a : ℕ) : sin (((x:ℝ)+1)*rnangle a i) =
    sin (((i:ℝ)+1)*rnangle a x) := by
  unfold rnangle
  congr 1
  ring

lemma rnExpand (a : ℕ) (x : ℤ) (hx : 0 ≤ x ∧ x < (a:ℤ)) :
    ∑ k ∈ range a, rnsineSum a k * rnS a k x = ((a:ℝ)+1)/2 := by
  have h : x.toNat < a := by omega
  have ex : (x.toNat : ℝ) = (x:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx.1
  simp only [rnsineSum,rnS,ite_eq_left hx,sum_mul]
  rw [sum_comm,← ex]
  calc
    _ = ∑ i ∈ range a, if i = x.toNat then ((a:ℝ)+1)/2 else 0 := by
      apply sum_congr rfl
      intro i hi
      refine Eq.trans ?_ (rnOrth (mem_range.mp hi) h)
      apply sum_congr rfl
      intro j _
      rw [rnSwap i j a,rnSwap x.toNat j a]
    _ = _ := by simp [h]

noncomputable def rnCoeff (a b k l : ℕ) :=
  4 / (((a:ℝ)+1)*((b:ℝ)+1)) * rnsineSum a k * rnsineSum b l
noncomputable def rnSurv (a b n : ℕ) (s : ℤ × ℤ) :=
  ∑ k ∈ range a, ∑ l ∈ range b, rnCoeff a b k l * rnLam a b k l ^ n * rnPhi a b k l s

lemma rnOut (a b n : ℕ) (s : ℤ × ℤ) (hs : s ∉ rnrectangle a b) :
    rnSurv a b n s = 0 := by
  rw [rnMem] at hs
  by_cases h : 0 ≤ s.1 ∧ s.1 < (a:ℤ)
  · have h' : ¬ (0 ≤ s.2 ∧ s.2 < (b:ℤ)) := fun e => hs ⟨h,e⟩
    simp [rnSurv,rnPhi,rnS,h']
  · simp [rnSurv,rnPhi,rnS,h]

lemma rnInitial (a b : ℕ) (s : ℤ × ℤ) (hs : s ∈ rnrectangle a b) :
    rnSurv a b 0 s = 1 := by
  obtain ⟨hx,hy⟩ := (rnMem a b s).mp hs
  calc
    _ = 4 / (((a:ℝ)+1)*((b:ℝ)+1)) *
        (∑ k ∈ range a, rnsineSum a k * rnS a k s.1) *
        (∑ l ∈ range b, rnsineSum b l * rnS b l s.2) := by
      unfold rnSurv
      rw [mul_sum (s := range a),sum_mul]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      unfold rnCoeff rnPhi
      ring
    _ = 1 := by rw [rnExpand _ _ hx,rnExpand _ _ hy]; field_simp; norm_num

lemma rnStepSurv (a b n : ℕ) (s : ℤ × ℤ) (hs : s ∈ rnrectangle a b) :
    rnSurv a b (n+1) s = (∑ i : Fin 4, rnSurv a b n (s + rnstep i)) / 4 := by
  unfold rnSurv
  conv_rhs => rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro k _
  conv_rhs => rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro l _
  rw [← mul_sum,mul_div_assoc,rnEigen a b k l s hs,pow_succ]
  ring

lemma rnZero (a b : ℕ) (s : ℤ × ℤ) :
    rnexitProb (rnrectangle a b) s 0 = 1 - rnSurv a b 0 s := by
  by_cases hs : s ∈ rnrectangle a b
  · rw [rnInitial _ _ _ hs]
    simp [rnexitProb,rnposition,hs]
  · rw [rnOut _ _ _ _ hs]
    simp [rnexitProb,rnposition,hs]

lemma rnDiff (a b n : ℕ) (s : ℤ × ℤ) :
    rnexitProb (rnrectangle a b) s (n+1) = rnSurv a b n s - rnSurv a b (n+1) s := by
  induction n generalizing s with
  | zero =>
    rw [rnRec]
    split_ifs with h
    · rw [rnInitial _ _ _ h, rnStepSurv _ _ _ _ h]
      simp_rw [rnZero]
      rw [sum_sub_distrib]
      norm_num
      ring
    · rw [rnOut _ _ _ _ h,rnOut _ _ _ _ h,sub_zero]
  | succ n ih =>
    rw [rnRec]
    split_ifs with h
    · rw [rnStepSurv a b (n+1) s h,rnStepSurv a b n s h]
      simp_rw [ih]
      rw [sum_sub_distrib,sub_div]
    · rw [rnOut _ _ _ _ h,rnOut _ _ _ _ h,sub_zero]


lemma rnCos {a k : ℕ} (hk : k < a) :
    -1 < cos (rnangle a k) ∧ cos (rnangle a k) < 1 := by
  obtain ⟨hp,hq⟩ := rnAngle hk
  have hi := Set.mem_Icc.mpr ⟨hp.le,hq.le⟩
  constructor
  · simpa using Real.strictAntiOn_cos hi (Set.right_mem_Icc.mpr pi_pos.le) hq
  · simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr pi_pos.le) hi hp

lemma rnNorm {a b k l : ℕ} (hk : k < a) (hl : l < b) :
    ‖rnLam a b k l‖ < 1 := by
  rw [Real.norm_eq_abs,abs_lt]
  unfold rnLam
  obtain ⟨h1,h2⟩ := rnCos hk
  obtain ⟨h3,h4⟩ := rnCos hl
  constructor <;> linarith

lemma rnSeries (x c : ℝ) (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => ((n:ℝ)+1)*(c*x^n-c*x^(n+1))) (c/(1-x)) := by
  have h := ((hasSum_coe_mul_geometric_of_norm_lt_one hx).add
    (hasSum_geometric_of_norm_lt_one hx)).mul_left (c*(1-x))
  have hn : 1-x ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt (le_abs_self x)
    (by simpa using hx : |x| < 1)).ne'
  convert h using 1
  · funext n
    ring
  · field_simp
    ring

lemma rnMeanPoint (a b : ℕ) (s : ℤ × ℤ) :
    (∑' n : ℕ, (n:ℝ)*rnexitProb (rnrectangle a b) s n) =
      ∑ k ∈ range a, ∑ l ∈ range b, rnCoeff a b k l * rnPhi a b k l s / (1-rnLam a b k l) := by
  apply HasSum.tsum_eq
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one,Nat.cast_zero,zero_mul,sub_zero,Nat.cast_add,Nat.cast_one]
  have hh := hasSum_sum (s := range a) (fun k hk =>
    hasSum_sum (s := range b) (fun l hl =>
      rnSeries (rnLam a b k l) (rnCoeff a b k l * rnPhi a b k l s)
        (rnNorm (mem_range.mp hk) (mem_range.mp hl))))
  convert hh using 1
  funext n
  rw [rnDiff]
  unfold rnSurv
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro l _
  ring

lemma rnCastInj : Function.Injective (fun p : ℕ × ℕ => ((p.1:ℤ),(p.2:ℤ))) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simpa using h

lemma rnCard (a b : ℕ) : (rnrectangle a b).card = a*b := by
  unfold rnrectangle
  rw [card_image_of_injective _ rnCastInj,card_product,card_range,card_range]

lemma rnPhiSum (a b k l : ℕ) :
    ∑ s ∈ rnrectangle a b, rnPhi a b k l s = rnsineSum a k * rnsineSum b l := by
  unfold rnrectangle rnsineSum
  rw [sum_image rnCastInj.injOn, sum_product, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  simp [rnPhi,rnS,mem_range.mp hi,mem_range.mp hj]

lemma rnResult (a b : ℕ) : rnmeanExit (rnrectangle a b) = rnformula a b := by
  unfold rnmeanExit rnformula
  simp_rw [rnMeanPoint]
  rw [rnCard,Nat.cast_mul,sum_comm,sum_div,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [sum_comm,sum_div,mul_sum]
  apply sum_congr rfl
  intro l _
  rw [← sum_div,← mul_sum,rnPhiSum]
  unfold rnCoeff rnLam
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring



theorem wishpool_solution : wishpool_target_prop := by
  intro a b _ _
  exact rnResult a b
