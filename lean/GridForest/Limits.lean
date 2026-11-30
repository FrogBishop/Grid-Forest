import GridForest.Paper

namespace GridForest.Paper
open GridForest.Net Filter Topology

noncomputable def surface (s : ℕ) : ℝ := ((F₃ s s s : ℝ) - 3*(s:ℝ)^3/5)/(s:ℝ)^2

theorem surface_nonneg (s : ℕ) : 0 ≤ surface s := by
  have h := threeFifths s s s
  have hn : 3*s^3 ≤ 5*F₃ s s s := by simpa [pow_succ,Nat.mul_assoc] using h
  have hr : (3:ℝ)*(s:ℝ)^3 ≤ 5*(F₃ s s s:ℝ) := by exact_mod_cast hn
  exact div_nonneg (by linarith) (sq_nonneg _)

theorem surface_upper (s : ℕ) (hs : 2≤s) : surface s ≤ 1/5 + 1/(s:ℝ) := by
  have hn : 5*F₃ s s s ≤ 3*s^3+s^2+4*s := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
    have h := cube_upper (m:=n) (by omega)
    change 5*(box n n n).maximum ≤ 3*(n+1)^3+(n+1)^2+4*(n+1)
    omega
  have hr : 5*(F₃ s s s : ℝ) ≤ 3*(s:ℝ)^3+(s:ℝ)^2+4*s := by exact_mod_cast hn
  have pos : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  apply (div_le_iff₀ (sq_pos_of_pos pos)).mpr
  have eq : (1/5 + 1/(s:ℝ))*(s:ℝ)^2 = (s:ℝ)^2/5+s := by field_simp; ring
  rw [eq]
  linarith

/-- The four inequalities of Section 5, without assuming convergence. -/
theorem surface_limits :
    0 ≤ liminf surface atTop ∧ liminf surface atTop ≤ limsup surface atTop ∧
    limsup surface atTop ≤ (1:ℝ)/5 := by
  let upper (s : ℕ) : ℝ := 1/5 + 1/(s:ℝ)
  have comp : surface ≤ᶠ[atTop] upper := (eventually_ge_atTop 2).mono (fun s hs => surface_upper s hs)
  have upperBound : IsBoundedUnder (· ≤ ·) atTop upper := by
    apply isBoundedUnder_of_eventually_le (a:=(2:ℝ))
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2:ℝ)≤n := by exact_mod_cast hn
    have hi : 1/(n:ℝ)≤1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    dsimp [upper]; linarith
  have bound : IsBoundedUnder (· ≤ ·) atTop surface := by
    apply isBoundedUnder_of_eventually_le (a:=(2:ℝ))
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2:ℝ)≤n := by exact_mod_cast hn
    have hi : 1/(n:ℝ)≤1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith [surface_upper n hn]
  have low : IsBoundedUnder (· ≥ ·) atTop surface :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall surface_nonneg)
  have conv : Tendsto upper atTop (𝓝 (1/5)) := by
    simpa [upper] using (tendsto_const_nhds (x:=(1:ℝ)/5)).add (tendsto_const_div_atTop_nhds_zero_nat 1)
  refine ⟨le_liminf_of_le bound.isCoboundedUnder_ge (Eventually.of_forall surface_nonneg),
    liminf_le_limsup bound low,?_⟩
  exact (limsup_le_limsup comp low.isCoboundedUnder_le upperBound).trans_eq conv.limsup_eq

private theorem linear_limit (f : ℕ→ℝ) (a C : ℝ)
    (err : ∀ n,0<n → a*n-C≤f n ∧ f n≤a*n+C) :
    Tendsto (fun n : ℕ => f n/(n:ℝ)) atTop (𝓝 a) := by
  have hz := tendsto_const_div_atTop_nhds_zero_nat C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => a-C/n) (h := fun n : ℕ => a+C/n)
    (by simpa using (tendsto_const_nhds (x:=a)).sub hz)
    (by simpa using (tendsto_const_nhds (x:=a)).add hz)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have pos : (0:ℝ)<n := by exact_mod_cast hn
    rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    exact (err _ hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have pos : (0:ℝ)<n := by exact_mod_cast hn
    rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
    exact (err _ hn).2

theorem strip34_density : Tendsto (fun k : ℕ => (F₃ 3 4 k:ℝ)/(12*k)) atTop (𝓝 (23/36)) := by
  have H := linear_limit (fun n => (F₃ 3 4 n:ℝ)/12) (23/36) 1 (by
    intro n hn
    have eq := box34 n hn
    have a : 23*n ≤ 3*F₃ 3 4 n := by omega
    have b : 3*F₃ 3 4 n ≤ 23*n+4 := by omega
    have aa : 23*(n:ℝ) ≤ 3*(F₃ 3 4 n:ℝ) := by exact_mod_cast a
    have bb : 3*(F₃ 3 4 n:ℝ) ≤ 23*n+4 := by exact_mod_cast b
    constructor <;> linarith)
  simpa only [div_div] using H

theorem strip33_density : Tendsto (fun k : ℕ => (F₃ 3 3 k:ℝ)/(9*k)) atTop (𝓝 (29/45)) := by
  have H := linear_limit (fun n => (F₃ 3 3 n:ℝ)/9) (29/45) 8 (by
    intro n hn
    have eq := box33 n hn
    unfold curve33 at eq
    have small : ∀ j : Fin 10,initial33[j.val]?.getD 0 ≤ 59 := by decide
    have bnd := small ⟨(n-1)%10,by omega⟩
    change initial33[(n-1)%10]?.getD 0 ≤ 59 at bnd
    have a : 58*n ≤ 10*F₃ 3 3 n+600 := by omega
    have b : 10*F₃ 3 3 n ≤ 58*n+600 := by omega
    have aa : 58*(n:ℝ) ≤ 10*(F₃ 3 3 n:ℝ)+600 := by exact_mod_cast a
    have bb : 10*(F₃ 3 3 n:ℝ) ≤ 58*n+600 := by exact_mod_cast b
    constructor <;> linarith)
  simpa only [div_div] using H

/-- The unrestricted thermodynamic limit, also for boxes of unequal side lengths. -/
theorem growing_boxes (a b c : ℕ→ℕ) (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop atTop) (hc : Tendsto c atTop atTop) :
    Tendsto (fun n => (F₃ (a n) (b n) (c n):ℝ)/((a n:ℝ)*(b n:ℝ)*(c n:ℝ))) atTop (𝓝 (3/5)) := by
  let U (n : ℕ) : ℝ := 3/5+(1/(a n:ℝ)+1/(b n:ℝ)+1/(c n:ℝ))/5
  have invn := tendsto_const_div_atTop_nhds_zero_nat 1
  have up : Tendsto U atTop (𝓝 (3/5)) := by
    have cv := (((invn.comp ha).add (invn.comp hb)).add (invn.comp hc)).div_const (5:ℝ)
    simpa [U,Function.comp_def] using (tendsto_const_nhds (x:=(3:ℝ)/5)).add cv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (3:ℝ)/5) (h:=U) tendsto_const_nhds up
  · filter_upwards [ha.eventually (eventually_ge_atTop 2), hb.eventually (eventually_ge_atTop 2),
      hc.eventually (eventually_ge_atTop 2)] with n h₁ h₂ h₃
    have p : 0<(a n:ℝ)*(b n:ℝ)*(c n:ℝ) := by positivity
    have h : 3*((a n:ℝ)*(b n:ℝ)*(c n:ℝ)) ≤ 5*(F₃ (a n) (b n) (c n):ℝ) := by
      exact_mod_cast threeFifths (a n) (b n) (c n)
    apply (le_div_iff₀ p).mpr; linarith
  · filter_upwards [ha.eventually (eventually_ge_atTop 2), hb.eventually (eventually_ge_atTop 2),
      hc.eventually (eventually_ge_atTop 2)] with n h₁ h₂ h₃
    obtain ⟨pa,qa⟩ := And.intro (show (0:ℝ)<a n by exact_mod_cast (show 0<a n by omega))
      (show (0:ℝ)<b n by exact_mod_cast (show 0<b n by omega))
    have ra : (0:ℝ)<c n := by exact_mod_cast (show 0<c n by omega)
    have h := sixFaceUpper _ _ _ h₁ h₂ h₃
    have hn : 5*F₃ (a n) (b n) (c n) ≤ 3*((a n)*(b n)*(c n)) +
        ((a n)*(b n)+(b n)*(c n)+(a n)*(c n)) := by omega
    have realH : 5*(F₃ (a n) (b n) (c n):ℝ) ≤ 3*((a n:ℝ)*(b n:ℝ)*(c n:ℝ)) +
        ((a n:ℝ)*(b n:ℝ)+(b n:ℝ)*(c n:ℝ)+(a n:ℝ)*(c n:ℝ)) := by exact_mod_cast hn
    apply (div_le_iff₀ (mul_pos (mul_pos pa qa) ra)).mpr
    have eq : U n*((a n:ℝ)*(b n:ℝ)*(c n:ℝ)) = (3*((a n:ℝ)*(b n:ℝ)*(c n:ℝ)) +
        ((a n:ℝ)*(b n:ℝ)+(b n:ℝ)*(c n:ℝ)+(a n:ℝ)*(c n:ℝ)))/5 := by
      dsimp [U]; field_simp [pa.ne',qa.ne',ra.ne']; ring
    rw [eq]; linarith

end GridForest.Paper
