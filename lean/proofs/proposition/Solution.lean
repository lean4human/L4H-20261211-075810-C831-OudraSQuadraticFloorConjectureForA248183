import Target

private theorem remainder_val (k : ℕ) :
    oudraRq k = 1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  induction k with
  | zero => norm_num [oudraRq]
  | succ k ih =>
    simp only [oudraRq] at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    rw [sub_add_eq_sub_sub, ih]
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    field_simp
    ring

private def threshold (k : ℕ) : ℕ := 2 * (k + 1) * (k + 2)

private theorem threshold_strict : StrictMono threshold := by
  intro a b h
  unfold threshold
  exact Nat.mul_lt_mul_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (by omega) (by decide))
    (by omega) (by omega)

private theorem admitted_iff {n k : ℕ} (hn : 1 ≤ n) :
    oudraRq k < 1 / (n : ℝ) ^ 2 ↔ n ^ 2 < threshold k := by
  rw [remainder_val, div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_num [threshold]
  exact_mod_cast (show ((n : ℝ) ^ 2 < 2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ↔
    ((n : ℝ) ^ 2 < 2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) from Iff.rfl)

private theorem exists_index (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ oudraRq k < 1 / (n : ℝ) ^ 2} k := by
  have hex : ∃ k : ℕ, 1 ≤ k ∧ oudraRq k < 1 / (n : ℝ)^2 := by
    refine ⟨n, hn, (admitted_iff hn).mpr ?_⟩
    unfold threshold
    nlinarith
  classical
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hk => Nat.find_min' hex hk⟩

private theorem cutoff_iff {d : ℕ → ℕ}
    (hd : ∀ n : ℕ, 1 ≤ n → IsLeast {k : ℕ | 1 ≤ k ∧ oudraRq k < 1 / (n : ℝ) ^ 2} (d n))
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : d n ≤ k ↔ n ^ 2 < threshold k := by
  constructor
  · intro h
    exact ((admitted_iff hn).mp (hd n hn).1.2).trans_le (threshold_strict.monotone h)
  · intro h
    exact (hd n hn).2 ⟨hk, (admitted_iff hn).mpr h⟩

private theorem square_mod_four (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h : n % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [pow_two, Nat.mul_mod]
  interval_cases (n % 4) <;> decide

private theorem twice_product_mod_four (m : ℕ) : (2 * m * (m + 1)) % 4 = 0 := by
  have h : m % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [Nat.mul_mod, Nat.mul_mod 2 m 4, Nat.add_mod]
  interval_cases (m % 4) <;> decide

private theorem closed_index (d : ℕ → ℕ)
    (hd : ∀ n : ℕ, 1 ≤ n → IsLeast {k : ℕ | 1 ≤ k ∧ oudraRq k < 1 / (n : ℝ) ^ 2} (d n))
    {n : ℕ} (hn : 2 ≤ n) :
    (d n : ℤ) = ⌊Real.sqrt ((n : ℝ) ^ 2 / 2 + 1) - 1 / 2⌋ := by
  let t : ℝ := Real.sqrt ((n : ℝ) ^ 2 / 2 + 1)
  let b := t - 1 / 2
  have ht : t ^ 2 = (n : ℝ) ^ 2 / 2 + 1 := Real.sq_sqrt (by positivity)
  have htp : 0 ≤ t := Real.sqrt_nonneg _
  have hnr : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hb : 1 ≤ b := by dsimp [b]; nlinarith
  let m := ⌊b⌋₊
  have hb0 : 0 ≤ b := by linarith
  have hm1 : 1 ≤ m := (Nat.le_floor_iff hb0).mpr (by simpa using hb)
  have hm : (m : ℝ) ≤ b := Nat.floor_le hb0
  have hl : b < (m : ℝ) + 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one b
  have hpol : 2 * b * (b + 1) = (n : ℝ) ^ 2 + 3 / 2 := by
    dsimp [b]
    nlinarith
  have hm_pol : 2 * (m : ℝ) * ((m : ℝ) + 1) ≤ (n : ℝ) ^ 2 + 3 / 2 := by
    rw [← hpol]
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ b + (m : ℝ) + 1 by linarith)]
  have hright : n ^ 2 < threshold m := by
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hh := mul_pos (sub_pos.mpr hl) (show 0 < b + (m : ℝ) + 2 by linarith)
    have hh' : (n : ℝ) ^ 2 < 2 * ((m : ℝ) + 1) * ((m : ℝ) + 2) := by nlinarith
    exact_mod_cast hh'
  have hleft : 2 * m * (m + 1) ≤ n ^ 2 := by
    have hs : 2 * m * (m + 1) ≤ n ^ 2 + 1 := by
      by_contra! hz
      have hz' : n ^ 2 + 2 ≤ 2 * m * (m + 1) := by omega
      have hr : (n : ℝ) ^ 2 + 2 ≤ 2 * (m : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hz'
      linarith
    have hm4 := twice_product_mod_four m
    rcases square_mod_four n with hmod | hmod <;>
      omega
  have hdim : d n = m := by
    have hn' : 1 ≤ n := by omega
    apply le_antisymm ((cutoff_iff hd hn' hm1).mpr hright)
    by_contra! hdn
    have hp : threshold (d n) ≤ 2 * m * (m + 1) := by
      have heq : threshold (m - 1) = 2 * m * (m + 1) := by
        unfold threshold
        rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega]
      rw [← heq]
      exact threshold_strict.monotone (by omega)
    have hc := (admitted_iff hn').mp (hd n hn').1.2
    omega
  rw [hdim]
  symm
  apply Int.floor_eq_iff.mpr
  change (((m : ℤ) : ℝ) ≤ b) ∧ b < ((m : ℤ) : ℝ) + 1
  push_cast
  exact ⟨hm, hl⟩

private theorem index_one (d : ℕ → ℕ)
    (hd : ∀ n : ℕ, 1 ≤ n → IsLeast {k : ℕ | 1 ≤ k ∧ oudraRq k < 1 / (n : ℝ) ^ 2} (d n)) :
    d 1 = 1 := by
  have hle : d 1 ≤ 1 := (cutoff_iff hd (by decide) (by decide)).mpr (by decide)
  exact le_antisymm hle (hd 1 (by decide)).1.1

private theorem step_index (d : ℕ → ℕ)
    (hd : ∀ n : ℕ, 1 ≤ n → IsLeast {k : ℕ | 1 ≤ k ∧ oudraRq k < 1 / (n : ℝ) ^ 2} (d n)) :
    ∀ n, 1 ≤ n → d (n + 1) = d n ∨ d (n + 1) = d n + 1 := by
  intro n hn
  have h1 := (hd n hn).1.1
  have h2 := (hd (n + 1) (by omega)).1.1
  have hlo : d n ≤ d (n + 1) := by
    apply (cutoff_iff hd hn h2).mpr
    exact (Nat.pow_le_pow_left (by omega) _).trans_lt
      ((admitted_iff (by omega)).mp (hd (n + 1) (by omega)).1.2)
  have hhi : d (n + 1) ≤ d n + 1 := by
    apply (cutoff_iff hd (by omega) (by omega)).mpr
    have h := (admitted_iff hn).mp (hd n hn).1.2
    have hnle : n ≤ 2 * d n + 3 := by
      by_contra! hbad
      have hsq := Nat.pow_le_pow_left (show 2 * d n + 4 ≤ n by omega) 2
      unfold threshold at h
      nlinarith
    unfold threshold at h ⊢
    nlinarith
  omega

private def lastIndex (j : ℕ) : ℕ := Nat.sqrt (threshold j - 1)

private theorem lastIndex_le (j n : ℕ) : n ≤ lastIndex j ↔ n ^ 2 < threshold j := by
  unfold lastIndex
  rw [Nat.le_sqrt']
  have hp : 0 < threshold j := by unfold threshold; positivity
  omega

private theorem lastIndex_pos (j : ℕ) : 1 ≤ lastIndex j :=
  (lastIndex_le j 1).mpr (by unfold threshold; nlinarith)

private theorem lastIndex_jump (d : ℕ → ℕ)
    (hd : ∀ n : ℕ, 1 ≤ n → IsLeast {k : ℕ | 1 ≤ k ∧ oudraRq k < 1 / (n : ℝ) ^ 2} (d n))
    {j : ℕ} (hj : 1 ≤ j) :
    d (lastIndex j) = j ∧ d (lastIndex j + 1) = j + 1 := by
  let e := lastIndex j
  have he : 1 ≤ e := lastIndex_pos j
  have hlo : d e ≤ j := (cutoff_iff hd he hj).2 ((lastIndex_le j e).1 le_rfl)
  have hhi : j < d (e + 1) := by
    apply lt_of_not_ge
    intro h
    have hh := (cutoff_iff hd (show 1 ≤ e + 1 by omega) hj).1 h
    exact (Nat.not_succ_le_self e) ((lastIndex_le j (e + 1)).2 hh)
  change d e = j ∧ d (e + 1) = j + 1
  rcases step_index d hd e he with h | h <;> omega

private theorem jump_at_lastIndex (d : ℕ → ℕ)
    (hd : ∀ n : ℕ, 1 ≤ n → IsLeast {k : ℕ | 1 ≤ k ∧ oudraRq k < 1 / (n : ℝ) ^ 2} (d n))
    {n : ℕ} (hn : 1 ≤ n) (jump : d (n + 1) = d n + 1) :
    n = lastIndex (d n) := by
  have hj := (hd n hn).1.1
  apply le_antisymm
  · exact (lastIndex_le (d n) n).2 ((cutoff_iff hd hn hj).1 le_rfl)
  · by_contra! h
    have hh := (lastIndex_le (d n) (n + 1)).1 (by omega)
    have hle := (cutoff_iff hd (show 1 ≤ n + 1 by omega) hj).2 hh
    omega

private theorem real_lastIndex (j : ℕ) :
    (lastIndex j : ℤ) = ⌈Real.sqrt ((threshold j : ℕ) : ℝ)⌉ - 1 ∧
      (lastIndex j : ℤ) = ⌊Real.sqrt (((threshold j : ℕ) : ℝ) - 1)⌋ := by
  let e := lastIndex j
  let T := threshold j
  have hT : 1 ≤ T := by dsimp [T, threshold]; nlinarith
  have hbelow : e ^ 2 < T := (lastIndex_le j e).1 le_rfl
  have habove : T ≤ (e + 1) ^ 2 := by
    by_contra! h
    exact (Nat.not_succ_le_self e) ((lastIndex_le j (e + 1)).2 h)
  have hel : ((e : ℝ) ^ 2) < (T : ℝ) := by exact_mod_cast hbelow
  have heh : (T : ℝ) ≤ ((e : ℝ) + 1) ^ 2 := by exact_mod_cast habove
  have hfloorl : ((e : ℝ) ^ 2) ≤ (T : ℝ) - 1 := by
    have hx : e ^ 2 + 1 ≤ T := by omega
    have hr : ((e : ℝ) ^ 2) + 1 ≤ (T : ℝ) := by exact_mod_cast hx
    linarith
  have hfloorh : (T : ℝ) - 1 < ((e : ℝ) + 1) ^ 2 := by linarith
  have hTr : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT0 : 0 ≤ (T : ℝ) - 1 := sub_nonneg.mpr hTr
  have hr0 : 0 ≤ (e : ℝ) := by positivity
  have hceil : ⌈Real.sqrt (T : ℝ)⌉ = (e : ℤ) + 1 := by
    apply Int.ceil_eq_iff.mpr
    push_cast
    simp only [add_sub_cancel_right]
    constructor
    · rwa [← Real.sqrt_sq hr0, Real.sqrt_lt_sqrt_iff (by positivity : 0 ≤ (e : ℝ) ^ 2)]
    · rw [← Real.sqrt_sq (by positivity : 0 ≤ (e : ℝ) + 1)]
      exact Real.sqrt_le_sqrt heh
  have hfloor : ⌊Real.sqrt ((T : ℝ) - 1)⌋ = (e : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor
    · rw [← Real.sqrt_sq hr0]
      exact Real.sqrt_le_sqrt hfloorl
    · rw [← Real.sqrt_sq (by positivity : 0 ≤ (e : ℝ) + 1)]
      exact (Real.sqrt_lt_sqrt_iff hT0).mpr hfloorh
  change (e : ℤ) = ⌈Real.sqrt (T : ℝ)⌉ - 1 ∧ (e : ℤ) = ⌊Real.sqrt ((T : ℝ) - 1)⌋
  rw [hceil, hfloor]
  simp

private theorem nth_jump (d : ℕ → ℕ)
    (hd : ∀ n : ℕ, 1 ≤ n → IsLeast {k : ℕ | 1 ≤ k ∧ oudraRq k < 1 / (n : ℝ) ^ 2} (d n))
    {j : ℕ} (hj : 1 ≤ j) :
    Nat.nth (fun n => 1 ≤ n ∧ d (n + 1) = d n + 1) (j - 1) = lastIndex j := by
  let p : ℕ → Prop := fun n => 1 ≤ n ∧ d (n + 1) = d n + 1
  let E : ℕ → ℕ := fun k => lastIndex (k + 1)
  have hE : StrictMono E := by
    intro a b hab
    apply lt_of_le_of_ne
    · exact Nat.sqrt_le_sqrt (Nat.sub_le_sub_right (threshold_strict.monotone (by omega)) _)
    · intro h
      have ha := (lastIndex_jump d hd (j := a + 1) (by omega)).1
      have hb := (lastIndex_jump d hd (j := b + 1) (by omega)).1
      change lastIndex (a + 1) = lastIndex (b + 1) at h
      rw [h, hb] at ha
      omega
  have inside : ∀ k, p (E k) := by
    intro k
    have hh := lastIndex_jump d hd (j := k + 1) (by omega)
    exact ⟨lastIndex_pos _, hh.2.trans (congrArg (· + 1) hh.1.symm)⟩
  have onto : ∀ n, p n → n ∈ Set.range E := by
    intro n h
    have hj' := (hd n h.1).1.1
    refine ⟨d n - 1, ?_⟩
    change lastIndex (d n - 1 + 1) = n
    rw [show d n - 1 + 1 = d n by omega]
    exact (jump_at_lastIndex d hd h.1 h.2).symm
  have hi : (Set.ofPred p).Infinite :=
    (Set.infinite_range_of_injective hE.injective).mono (by rintro _ ⟨k, rfl⟩; exact inside k)
  have hnext := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := p) E
    (by
      intro n hn
      obtain ⟨k, hk⟩ := onto n hn
      exact ⟨k, fun h => (hi h).elim, hk⟩)
    (fun k _ => inside k) (hE.strictMonoOn _)
  have hEq := hnext (x := j - 1) (fun h => (hi h).elim)
  change lastIndex (j - 1 + 1) = Nat.nth p (j - 1) at hEq
  rw [show j - 1 + 1 = j by omega] at hEq
  exact hEq.symm

private theorem count_jumps (d : ℕ → ℕ)
    (hd : ∀ n : ℕ, 1 ≤ n → IsLeast {k : ℕ | 1 ≤ k ∧ oudraRq k < 1 / (n : ℝ) ^ 2} (d n))
    (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => d (n + 1) = d n + 1)).card = d (N + 1) - 1 := by
  induction N with
  | zero => simp [index_one d hd]
  | succ N ih =>
    have notin : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (show 1 ≤ N + 1 by omega), Finset.filter_insert]
    rcases step_index d hd (N + 1) (by omega) with h | h
    · have hn : ¬d (N + 1 + 1) = d (N + 1) + 1 := by omega
      rw [ite_eq_right hn, ih, h]
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (fun hk => notin (Finset.mem_filter.mp hk).1),
        ih, h]
      have hpos := (hd (N + 1) (by omega)).1.1
      omega

private theorem index_bounds (d : ℕ → ℕ)
    (hd : ∀ n : ℕ, 1 ≤ n → IsLeast {k : ℕ | 1 ≤ k ∧ oudraRq k < 1 / (n : ℝ) ^ 2} (d n))
    {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / Real.sqrt 2 - 2 ≤ d n ∧ (d n : ℝ) ≤ (n : ℝ) / Real.sqrt 2 + 1 := by
  let u := (n : ℝ) / Real.sqrt 2
  let v := Real.sqrt ((n : ℝ) ^ 2 / 2 + 1)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hsq : u ^ 2 = (n : ℝ) ^ 2 / 2 := by
    dsimp [u]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hv2 : v ^ 2 = (n : ℝ) ^ 2 / 2 + 1 := Real.sq_sqrt (by positivity)
  have hl : u ≤ v := (sq_le_sq₀ hu hv).mp (by linarith)
  have hhi : v ≤ u + 1 := (sq_le_sq₀ hv (by linarith)).mp (by nlinarith)
  have he : (d n : ℤ) = ⌊v - 1 / 2⌋ := closed_index d hd hn
  have hf := Int.floor_eq_iff.mp he.symm
  push_cast at hf
  change u - 2 ≤ (d n : ℝ) ∧ (d n : ℝ) ≤ u + 1
  constructor <;> linarith [hf.1, hf.2]

open Filter Topology in
private theorem density_jumps (d : ℕ → ℕ)
    (hd : ∀ n : ℕ, 1 ≤ n → IsLeast {k : ℕ | 1 ≤ k ∧ oudraRq k < 1 / (n : ℝ) ^ 2} (d n)) :
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => d (n + 1) = d n + 1)).card : ℝ) / N)
      atTop (𝓝 (1 / Real.sqrt 2)) := by
  let slope : ℝ := 1 / Real.sqrt 2
  have hs : 0 ≤ slope := by dsimp [slope]; positivity
  have hv : slope ≤ 1 := by
    have h : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    dsimp [slope]
    apply (div_le_iff₀ (show 0 < Real.sqrt 2 by positivity)).2
    rw [one_mul]
    exact h
  have hlow : Tendsto (fun N : ℕ => slope - 3 / (N : ℝ)) atTop (𝓝 slope) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ))
  have hhigh : Tendsto (fun N : ℕ => slope + 1 / (N : ℝ)) atTop (𝓝 slope) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hn
    have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hD := (hd (N + 1) (by omega)).1.1
    rw [count_jumps d hd, Nat.cast_sub hD, Nat.cast_one, le_div_iff₀ hpos]
    have h := (index_bounds d hd (n := N + 1) (by omega)).1
    push_cast at h
    have hproduct :
        (slope - 3 / (N : ℝ)) * (N : ℝ) = slope * (N : ℝ) - 3 := by
      field_simp
    rw [hproduct]
    have he : ((N : ℝ) + 1) / Real.sqrt 2 = (N : ℝ) * slope + slope := by
      dsimp [slope]
      ring
    rw [he] at h
    nlinarith
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hn
    have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hD := (hd (N + 1) (by omega)).1.1
    rw [count_jumps d hd, Nat.cast_sub hD, Nat.cast_one, div_le_iff₀ hpos]
    have h := (index_bounds d hd (n := N + 1) (by omega)).2
    push_cast at h
    have hproduct :
        (slope + 1 / (N : ℝ)) * (N : ℝ) = slope * (N : ℝ) + 1 := by
      field_simp
    rw [hproduct]
    have he : ((N : ℝ) + 1) / Real.sqrt 2 = (N : ℝ) * slope + slope := by
      dsimp [slope]
      ring
    rw [he] at h
    nlinarith

open Filter Topology in
private theorem density_plateaus (d : ℕ → ℕ)
    (hd : ∀ n : ℕ, 1 ≤ n → IsLeast {k : ℕ | 1 ≤ k ∧ oudraRq k < 1 / (n : ℝ) ^ 2} (d n)) :
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => d (n + 1) = d n)).card : ℝ) / N)
      atTop (𝓝 (1 - 1 / Real.sqrt 2)) := by
  apply (tendsto_const_nhds.sub (density_jumps d hd)).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hn
  have hpos : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have he : (Finset.Icc 1 N).filter (fun n => d (n + 1) = d n) =
      (Finset.Icc 1 N).filter (fun n => ¬d (n + 1) = d n + 1) := by
    ext n
    simp only [Finset.mem_filter]
    by_cases hmem : n ∈ Finset.Icc 1 N
    · have hn' := (Finset.mem_Icc.mp hmem).1
      rcases step_index d hd n hn' with h | h <;> simp [h, hmem]
    · simp [hmem]
  have hc : (Finset.Icc 1 N).card = N := by simp [Nat.card_Icc]
  have hadd := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc 1 N) (p := fun n => d (n + 1) = d n + 1)
  rw [← he, hc] at hadd
  have hcast : _ := congrArg (fun n : ℕ => (n : ℝ)) hadd
  push_cast at hcast
  field_simp
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨exists_index, fun d hd => ?_⟩
  refine ⟨index_one d hd, fun n hn => closed_index d hd hn, step_index d hd,
    density_plateaus d hd, density_jumps d hd, fun j hj => ?_⟩
  rw [nth_jump d hd hj]
  exact real_lastIndex j
