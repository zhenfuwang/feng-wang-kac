import FengWangKac.ReferenceFloorShell

/-!
# Scope of the high-energy change of reference

Conservation of the entire energy law and contraction of the branch
entropy against the Maxwellian do not by themselves give the constant
depending only on the initial upper Gaussian in Lemma 3.3. This is a
static obstruction to that argument. The two densities are compared by
a coordinate permutation, without claiming a Kac or Landau trajectory.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.ReferenceFloor

variable {N : ℕ} {d ε q : ℝ}

private theorem lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    -y ≤ x * log (x / y) := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using hy.le
  have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne', sub_mul (y / x), div_mul_cancel₀ _ hx.ne'] at h
  rw [log_div hx.ne' hy.ne']
  linarith

private theorem branch_integrable {F Y : Configuration N → ℝ} {A : ℝ}
    (hY : ∀ V, 0 < Y V) (iY : Integrable Y)
    (hF : ∀ V, 0 ≤ F V) (iF : Integrable F) (hA : ∀ V, F V ≤ A * Y V) :
    Integrable (entropyDensity F Y) := by
  have hu : entropyDensity F Y ≤ᵐ[volume] fun V => F V * A := by
    filter_upwards with V
    apply mul_le_mul_of_nonneg_left _ (hF V)
    exact (log_le_self (div_nonneg (hF V) (hY V).le)).trans ((div_le_iff₀ (hY V)).mpr (hA V))
  have hl : -Y ≤ᵐ[volume] entropyDensity F Y := ae_of_all _ fun V => lower (hF V) (hY V)
  exact integrable_of_le_of_le
    (iF.aemeasurable.mul (iF.aemeasurable.div iY.aemeasurable).log).aestronglyMeasurable
    hl hu iY.neg (iF.mul_const A)

def initialProduct (N : ℕ) (ε : ℝ) :=
  tensorDensity (N := N) (density (radius+3) ε)

def comparison (N : ℕ) (ε q : ℝ) :=
  localizedDensity (high N) (initialProduct N ε ∘ exchange N) q

private theorem product_comparison (hε : 0 < ε) (hε' : ε ≤ 1)
    (V : Configuration N) : initialProduct N ε (exchange N V) ≤ (2/ε)^N * initialProduct N ε V := by
  let f := density (radius+3) ε
  have hp := density_pos (radius+3) hε hε'
  have h (v : Velocity) : f (swap v) ≤ 2 / ε * f v := by
    have hm : maxwellian (swap v) = maxwellian v := by simp [maxwellian]
    apply (density_bounds (radius+3) hε hε' (swap v)).2.trans
    rw [hm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (density_bounds (radius+3) hε hε' v).1
      (by positivity : 0 ≤ (2:ℝ) / ε))
    exact le_of_eq (by field_simp)
  have hprod := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => (hp (swap (V i))).le) (fun i _ => h (V i))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hprod
  exact hprod

private theorem integrable_data (hε : 0 < ε) (hε' : ε ≤ 1)
    (hq : 0 < q) (N : ℕ) :
    (∀ V, 0 ≤ comparison N ε q V) ∧
      Integrable (entropyDensity (comparison N ε q) (initialProduct N ε)) := by
  let Y := initialProduct N ε
  have hp : ∀ V, 0 < Y V := tensorDensity_pos (density_pos _ hε hε')
  have hi : Integrable Y := Integrable.of_integral_ne_zero
    ((tensorDensity_mass_one (density_mass _ _)).trans_ne one_ne_zero)
  have hF (V) : 0 ≤ comparison N ε q V :=
    div_nonneg (mul_nonneg (high_range V).1 (hp (exchange N V)).le) hq.le
  have iF : Integrable (comparison N ε q) := by
    apply Integrable.div_const
    have hc : Continuous (high N) := continuous_const.sub (energyCutoff_smooth _).continuous
    exact (((preserving N).integrable_comp_emb (exchange N).measurableEmbedding).mpr hi).bdd_mul
      hc.aestronglyMeasurable ⟨1,fun V => by
        rw [Real.norm_of_nonneg (high_range V).1]
        exact (high_range V).2⟩
  refine ⟨hF, branch_integrable (A := (2/ε)^N / q) hp hi hF iF fun V => ?_⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (hp (exchange N V)).le (high_range V).2).trans
      (product_comparison hε hε' V)) hq.le

private theorem shell_product (hε' : ε ≤ 1)
    {V : Configuration N} (hv : shell V ≠ 0) :
    initialProduct N ε V = tensorDensity maxwellian V * ε^N ∧
      tensorDensity maxwellian V ≤ initialProduct N ε (exchange N V) := by
  have hp := (shell_region hv).2
  have he (i : Fin N) : density (radius+3) ε (V i) = maxwellian (V i) * ε :=
    density_plateau _ _ _ (hp i)
  refine ⟨by simp [initialProduct,tensorDensity,he,Finset.prod_mul_distrib],?_⟩
  apply Finset.prod_le_prod (fun i _ => (maxwellian_pos (V i)).le)
  intro i _
  have ht : perturb (radius+3) (V i) = 1 := by
    have h₁ : 1 ≤ angle (V i) := by
      by_contra! h
      exact hp i (by rw [plateau,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le),zero_mul])
    have h₂ : bracket (V i) ≤ radius+3 := by
      by_contra! h
      exact hp i (by rw [plateau,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le),mul_zero])
    rw [perturb,fluxCutoff_one h₂,smoothTransition.one_of_one_le h₁,
      smoothTransition.zero_of_nonpos (by linarith : -angle (V i) ≤ 0)]
    norm_num
  rw [density,exchange_apply,swap_perturb,ht,
    show maxwellian (swap (V i)) = maxwellian (V i) by simp [maxwellian]]
  exact le_mul_of_one_le_right (maxwellian_pos _).le (by linarith)

private theorem shell_log_cost (hε : 0 < ε) (hε' : ε ≤ 1)
    (he : log ε = -d) (hq : 0 < q) (hq' : q ≤ 1)
    {V : Configuration N} (hv : shell V ≠ 0) :
    shell V ≤ q * comparison N ε q V ∧
      d * N ≤ log (comparison N ε q V / initialProduct N ε V) := by
  obtain ⟨h₁,h₂⟩ := shell_product hε' hv
  have hp := tensorDensity_pos maxwellian_pos V
  have hx : q * comparison N ε q V = initialProduct N ε (exchange N V) := by
    rw [comparison,localizedDensity,(shell_region hv).1,one_mul,mul_div_cancel₀ _ hq.ne']
    rfl
  have h₃ : tensorDensity maxwellian V ≤ comparison N ε q V := by
    refine (h₂.trans_eq hx.symm).trans ?_
    exact mul_le_of_le_one_left (pos_of_mul_pos_right
      (hp.trans_le (h₂.trans_eq hx.symm)) hq.le).le hq'
  refine ⟨(shell_bounds V).2.trans (h₂.trans_eq hx.symm),?_⟩
  have hpos := hp.trans_le h₃
  rw [h₁, log_div hpos.ne' (mul_pos hp (pow_pos hε _)).ne',
    log_mul hp.ne' (pow_pos hε _).ne', log_pow, he]
  linarith only [log_le_log hp h₃]

theorem cost_lower_bound (hN : 0 < N) (hd : 0 < d)
    (hq : 0 < q) (hq' : q ≤ 1) :
    d * (∫ V : Configuration N, shell V) - 1 / N ≤
      q * normalizedEntropy (comparison N (exp (-d)) q) (initialProduct N (exp (-d))) := by
  let ε := exp (-d)
  let Y := initialProduct N ε
  let D := comparison N ε q
  have hε : 0 < ε := exp_pos _
  have hε' : ε ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hd.le)
  obtain ⟨hn,hi⟩ := integrable_data hε hε' hq N
  have hp : ∀ V, 0 < Y V := tensorDensity_pos (density_pos _ hε hε')
  have hm : (∫ V, Y V) = 1 := tensorDensity_mass_one (density_mass _ _)
  have iY := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hle (V : Configuration N) :
      d * N * shell V - Y V ≤ q * entropyDensity D Y V := by
    by_cases hv : shell V = 0
    · rw [hv,mul_zero,zero_sub]
      have hh : -Y V ≤ entropyDensity D Y V := lower (hn V) (hp V)
      exact le_trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hq') (hp V).le] :
        -Y V ≤ q * -Y V) (mul_le_mul_of_nonneg_left hh hq.le)
    · obtain ⟨hs,hl⟩ := shell_log_cost hε hε' (log_exp _) hq hq' hv
      rw [entropyDensity, ← mul_assoc, mul_comm (q * D V)]
      exact (sub_le_self _ (hp V).le).trans
        (mul_le_mul hl hs (shell_bounds V).1 ((by positivity : 0 ≤ d * (N:ℝ)).trans hl))
  have h := integral_mono (((shell_integrable N).const_mul (d*N)).sub' iY)
    (hi.const_mul q) hle
  rw [integral_sub ((shell_integrable N).const_mul _) iY, integral_const_mul, hm,
    integral_const_mul] at h
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [normalizedEntropy]
  apply (mul_le_mul_iff_right₀ hN').mp
  rw [mul_sub, mul_div_cancel₀ _ hN'.ne', mul_left_comm (N:ℝ) q,
    mul_inv_cancel_left₀ hN'.ne']
  linarith only [h]

/-- At every fixed particle count the static hypotheses of the
energy-law and Maxwellian comparison allow arbitrarily large weighted
high-energy relative entropy, even with identical initial and final
one-particle reference. This tests the proof inputs, not the PDE. -/
theorem high_entropy_unbounded (hN : 0 < N) (B : ℝ) :
    ∃ (a : InitialBounds) (f : Velocity → ℝ) (F : Configuration N → ℝ) (q : ℝ),
      a.L₀ = envelope ∧ InitialDensity a f ∧ ContDiff ℝ ∞ f ∧
      (∀ V, 0 < F V) ∧ (∫ V, F V) = 1 ∧
      PreservesEnergyLaw (tensorDensity f) F ∧
      q = 1 - cutoffMass (smoothCutoff envelope) (tensorDensity (N := N) f) ∧
      0 < q ∧ q ≤ exp (-2 * (N:ℝ)) ∧
      MaxwellianEntropyContraction
        (localizedDensity (high N) (tensorDensity f) q) (localizedDensity (high N) F q) ∧
      Integrable (entropyDensity (localizedDensity (high N) F q) (tensorDensity f)) ∧
      B < q * normalizedEntropy (localizedDensity (high N) F q) (tensorDensity f) := by
  let m := ∫ V : Configuration N, shell V
  have hm : 0 < m := shell_mass_pos hN
  let d := (|B| + 1 / (N:ℝ) + 1) / m
  have hd : 0 < d := by unfold d; positivity
  have hB : B < d * m - 1 / N := by
    rw [show d * m = _ from div_mul_cancel₀ (|B| + 1/(N:ℝ) + 1) hm.ne']
    linarith only [le_abs_self B]
  let ε := exp (-d)
  let f := density (radius+3) ε
  let Y := initialProduct N ε
  let q := 1 - cutoffMass (smoothCutoff envelope) Y
  have hε : 0 < ε := exp_pos _
  have hε' : ε ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hd.le)
  obtain ⟨a,ha,hf⟩ := initial (R := radius+3) (by linarith [radius_ge_two]) hε hε'
  have hp : ∀ V, 0 < Y V := tensorDensity_pos hf.pos
  have hmass : (∫ V, Y V) = 1 := tensorDensity_mass_one hf.mass
  have hq : 0 < q := discardedMass_pos hN hp hmass envelope
  have htail : q ≤ exp (-2 * (N:ℝ)) :=
    cutoffMass_tail_of_gaussian hN envelope_pos hf.nonneg hf.mass
      (ae_of_all _ (density_gaussian _ hε hε')) (smoothCutoff_measurable _)
      (smoothCutoff_range _) (smoothCutoff_one _)
  have hq' : q ≤ 1 := htail.trans (exp_le_one_iff.mpr (by
    have := Nat.cast_nonneg (α := ℝ) N
    linarith))
  exact ⟨a,f,Y ∘ exchange N,q,ha,hf,density_smooth _ _,fun V => hp (exchange N V),
    ((preserving N).integral_comp (exchange N).measurableEmbedding Y).trans hmass,
    exchange_law Y,rfl,hq,htail,exchange_contraction Y q,
    (integrable_data hε hε' hq N).2,hB.trans_le (cost_lower_bound hN hd hq hq')⟩

end FengWangKac.ReferenceFloor
