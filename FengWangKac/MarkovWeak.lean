import FengWangKac.Markov
import FengWangKac.ExchangeableMixture

/-!
# Constructing a Markov operator from weak well-posedness

Assume existence and uniqueness up to almost-everywhere equality for
probability densities. Convex mixtures determine an additive evolution on
nonnegative L¹ densities of arbitrary mass. Subtraction gives a well-defined
linear evolution of signed L¹ densities. The data-processing theorem then
applies at every pair of times, including for the energy-localized solutions.
-/

noncomputable section
open MeasureTheory

namespace FengWangKac

/-- The well-posedness hypothesis concerns probability densities only.
Equality at each time is equality almost everywhere in configuration space. -/
structure WeakKacWellPosed (N : ℕ) : Prop where
  exists_solution : ∀ D : Configuration N → ℝ, (∀ᵐ V ∂volume, 0 ≤ D V) →
    (∫ V, D V) = 1 → ∃ F, IsWeakKacSolution F ∧ F 0 =ᵐ[volume] D
  unique : ∀ {F G : ℝ → Configuration N → ℝ}, IsWeakKacSolution F → IsWeakKacSolution G →
    F 0 =ᵐ[volume] G 0 → ∀ t, 0 ≤ t → F t =ᵐ[volume] G t

namespace WeakKacWellPosed

variable {N : ℕ} {t : ℝ}
variable {x y z w : ConfigurationL1 N}

/-- The graph of the evolution on nonnegative densities of arbitrary mass. -/
private def PositiveStep (t : ℝ) (x y : ConfigurationL1 N) : Prop :=
  ∃ (a : ℝ) (F : ℝ → Configuration N → ℝ), 0 ≤ a ∧ IsWeakKacSolution F ∧
    (⇑x =ᵐ[volume] fun V => a * F 0 V) ∧ (⇑y =ᵐ[volume] fun V => a * F t V)

private theorem mass_scaled {x : ConfigurationL1 N} {D : Configuration N → ℝ}
    {a : ℝ} (h : ⇑x =ᵐ[volume] fun V => a * D V) (hm : (∫ V, D V) = 1) :
    (∫ V, x V) = a := by
  rw [integral_congr_ae h, integral_const_mul, hm, mul_one]

private theorem PositiveStep.mass (h : PositiveStep t x y) (ht : 0 ≤ t) :
    (∫ V, y V) = ∫ V, x V := by
  obtain ⟨a, F, _, hF, hx, hy⟩ := h
  rw [mass_scaled hx (hF.mass 0 le_rfl), mass_scaled hy (hF.mass t ht)]

private theorem PositiveStep.nonneg (h : PositiveStep t x y) (ht : 0 ≤ t) :
    ∀ᵐ V ∂volume, 0 ≤ y V := by
  obtain ⟨a, F, ha, hF, _, hy⟩ := h
  filter_upwards [hy, hF.nonneg t ht] with V hv hn
  exact (mul_nonneg ha hn).trans_eq hv.symm

private theorem PositiveStep.unique (h : PositiveStep t x y) (k : PositiveStep t x z)
    (hw : WeakKacWellPosed N) (ht : 0 ≤ t) : y = z := by
  obtain ⟨a, F, ha, hF, hx, hy⟩ := h
  obtain ⟨b, G, _, hG, hx', hz⟩ := k
  have hab := (mass_scaled hx (hF.mass 0 le_rfl)).symm.trans (mass_scaled hx' (hG.mass 0 le_rfl))
  subst b
  apply Lp.ext
  rcases ha.eq_or_lt with rfl | ha
  · filter_upwards [hy, hz] with V hv hw
    simp [hv, hw]
  have h₀ : F 0 =ᵐ[volume] G 0 := by
    filter_upwards [hx, hx'] with V hv hw
    exact mul_left_cancel₀ ha.ne' (hv.symm.trans hw)
  filter_upwards [hy, hz, hw.unique hF hG h₀ t ht] with V hv hw he
  rw [hv, hw, he]

private theorem PositiveStep.smul (h : PositiveStep t x y) {r : ℝ} (hr : 0 ≤ r) :
    PositiveStep t (r • x) (r • y) := by
  obtain ⟨a, F, ha, hF, hx, hy⟩ := h
  refine ⟨r * a, F, mul_nonneg hr ha, hF, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul r x, hx] with V he hv
    simp only [he, Pi.smul_apply, smul_eq_mul, hv, mul_assoc]
  · filter_upwards [Lp.coeFn_smul r y, hy] with V he hv
    simp only [he, Pi.smul_apply, smul_eq_mul, hv, mul_assoc]

private theorem PositiveStep.add (h : PositiveStep t x y) (k : PositiveStep t z w) :
    PositiveStep t (x + z) (y + w) := by
  obtain ⟨a, F, ha, hF, hx, hy⟩ := h
  obtain ⟨b, G, hb, hG, hz, hw⟩ := k
  rcases (add_nonneg ha hb).eq_or_lt with hab | hab
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    refine ⟨0, F, le_rfl, hF, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add x z, hx, hz] with V he hv hu
      simp only [he, Pi.add_apply, hv, hu, ha', hb', zero_mul, add_zero]
    · filter_upwards [Lp.coeFn_add y w, hy, hw] with V he hv hu
      simp only [he, Pi.add_apply, hv, hu, ha', hb', zero_mul, add_zero]
  have hmix := hF.mix hG (div_nonneg ha hab.le) (div_nonneg hb hab.le)
    (by rw [← add_div, div_self hab.ne'])
  refine ⟨a + b, _, hab.le, hmix, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add x z, hx, hz] with V he hv hu
    rw [he, Pi.add_apply, hv, hu, mul_add, ← mul_assoc, ← mul_assoc (a + b),
      mul_div_cancel₀ _ hab.ne', mul_div_cancel₀ _ hab.ne']
  · filter_upwards [Lp.coeFn_add y w, hy, hw] with V he hv hu
    rw [he, Pi.add_apply, hv, hu, mul_add, ← mul_assoc, ← mul_assoc (a + b),
      mul_div_cancel₀ _ hab.ne', mul_div_cancel₀ _ hab.ne']

private theorem positive_exists (hw : WeakKacWellPosed N) (ht : 0 ≤ t)
    (x : ConfigurationL1 N) (hx : ∀ᵐ V ∂volume, 0 ≤ x V) :
    ∃ y, PositiveStep t x y := by
  let a := ∫ V, x V
  have ha : 0 ≤ a := integral_nonneg_of_ae hx
  rcases ha.eq_or_lt with hzero | ha
  · obtain ⟨F, hF, _⟩ := hw.exists_solution (tensorDensity maxwellian)
      (ae_of_all _ fun V => (tensorDensity_pos maxwellian_pos V).le)
      (tensorDensity_mass_one integral_maxwellian)
    have hx' := (integral_eq_zero_iff_of_nonneg_ae hx (L1.integrable_coeFn x)).mp hzero.symm
    refine ⟨x, 0, F, le_rfl, hF, ?_, ?_⟩
    · simpa only [zero_mul, Pi.zero_def] using hx'
    · simpa only [zero_mul, Pi.zero_def] using hx'
  obtain ⟨F, hF, heq⟩ := hw.exists_solution (fun V => x V / a)
    (hx.mono fun _ hv => div_nonneg hv ha.le)
    (by rw [integral_div]; exact div_self ha.ne')
  have iY := (hF.integrable ht).const_mul a
  refine ⟨iY.toL1 _, a, F, ha.le, hF, ?_, iY.coeFn_toL1⟩
  filter_upwards [heq] with V hv
  rw [hv, mul_div_cancel₀ _ ha.ne']

/-- Extend the graph by differences. Uniqueness on the positive cone
ensures that every decomposition gives the same image. -/
private def SignedStep (t : ℝ) (x y : ConfigurationL1 N) : Prop :=
  ∃ u v p q : ConfigurationL1 N, PositiveStep t u p ∧ PositiveStep t v q ∧
    x = u - v ∧ y = p - q

private theorem PositiveStep.signed (h : PositiveStep t x y) : SignedStep t x y := by
  have h₀ : PositiveStep t (0 : ConfigurationL1 N) 0 := by
    simpa only [zero_smul] using h.smul (le_rfl : (0 : ℝ) ≤ 0)
  exact ⟨x, 0, y, 0, h, h₀, (sub_zero _).symm, (sub_zero _).symm⟩

private theorem SignedStep.unique (h : SignedStep t x y) (k : SignedStep t x z)
    (hw : WeakKacWellPosed N) (ht : 0 ≤ t) : y = z := by
  obtain ⟨u, v, p, q, hu, hv, hx, hy⟩ := h
  obtain ⟨u', v', p', q', hu', hv', hx', hz⟩ := k
  have he : u + v' = u' + v := sub_eq_sub_iff_add_eq_add.mp (hx.symm.trans hx')
  have h₁ := hu.add hv'
  rw [he] at h₁
  rw [hy, hz, sub_eq_sub_iff_add_eq_add]
  exact h₁.unique (hu'.add hv) hw ht

private theorem SignedStep.add (h : SignedStep t x y) (k : SignedStep t z w) :
    SignedStep t (x + z) (y + w) := by
  obtain ⟨u, v, p, q, hu, hv, hx, hy⟩ := h
  obtain ⟨u', v', p', q', hu', hv', hz, hw⟩ := k
  refine ⟨_, _, _, _, hu.add hu', hv.add hv', ?_, ?_⟩
  · rw [hx, hz, sub_add_sub_comm]
  · rw [hy, hw, sub_add_sub_comm]

private theorem SignedStep.smul (h : SignedStep t x y) (r : ℝ) :
    SignedStep t (r • x) (r • y) := by
  obtain ⟨u, v, p, q, hu, hv, hx, hy⟩ := h
  rw [hx, hy, smul_sub, smul_sub]
  rcases le_total 0 r with hr | hr
  · exact ⟨_, _, _, _, hu.smul hr, hv.smul hr, rfl, rfl⟩
  · refine ⟨_, _, _, _, hv.smul (neg_nonneg.mpr hr), hu.smul (neg_nonneg.mpr hr), ?_, ?_⟩
    · rw [neg_smul, neg_smul, neg_sub_neg]
    · rw [neg_smul, neg_smul, neg_sub_neg]

private theorem SignedStep.mass (h : SignedStep t x y) (ht : 0 ≤ t) :
    (∫ V, y V) = ∫ V, x V := by
  obtain ⟨u, v, p, q, hu, hv, hx, hy⟩ := h
  rw [hx, hy, integral_congr_ae (Lp.coeFn_sub _ _), integral_congr_ae (Lp.coeFn_sub u v),
    integral_sub' (L1.integrable_coeFn p) (L1.integrable_coeFn q),
    integral_sub' (L1.integrable_coeFn u) (L1.integrable_coeFn v), hu.mass ht, hv.mass ht]

private theorem signed_exists (hw : WeakKacWellPosed N) (ht : 0 ≤ t) (x : ConfigurationL1 N) :
    ∃ y, SignedStep t x y := by
  have hp : ∀ᵐ V ∂volume, 0 ≤ Lp.posPart x V := by
    filter_upwards [Lp.coeFn_posPart x] with V hv
    rw [hv]
    exact le_max_right _ _
  have hq : ∀ᵐ V ∂volume, 0 ≤ Lp.negPart x V := by
    filter_upwards [Lp.coeFn_negPart_eq_max x] with V hv
    rw [hv]
    exact le_max_right _ _
  obtain ⟨p, hu⟩ := positive_exists hw ht _ hp
  obtain ⟨q, hv⟩ := positive_exists hw ht _ hq
  refine ⟨p - q, _, _, _, _, hu, hv, ?_, rfl⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (Lp.posPart x) (Lp.negPart x), Lp.coeFn_posPart x,
    Lp.coeFn_negPart x] with V he hv hw
  rw [he, Pi.sub_apply, hv, hw, sub_neg_eq_add, max_add_min, add_zero]

/-- The operator at a fixed nonnegative time, determined by weak well-posedness. -/
def propagator (hw : WeakKacWellPosed N) (t : ℝ) (ht : 0 ≤ t) : MarkovOperator N where
  op :=
    { toFun := fun x => (signed_exists hw ht x).choose
      map_add' := fun x y => (signed_exists hw ht (x + y)).choose_spec.unique
        ((signed_exists hw ht x).choose_spec.add (signed_exists hw ht y).choose_spec) hw ht
      map_smul' := fun r x => (signed_exists hw ht (r • x)).choose_spec.unique
        ((signed_exists hw ht x).choose_spec.smul r) hw ht }
  positive := by
    intro x hx
    obtain ⟨y, hy⟩ := positive_exists hw ht x hx
    change ∀ᵐ V ∂volume, 0 ≤ (signed_exists hw ht x).choose V
    rw [(signed_exists hw ht x).choose_spec.unique hy.signed hw ht]
    exact hy.nonneg ht
  mass := fun x => (signed_exists hw ht x).choose_spec.mass ht

/-- This operator sends the initial density of every weak solution to its
density at time `t`. -/
theorem propagator_carries (hw : WeakKacWellPosed N) {F : ℝ → Configuration N → ℝ}
    (hF : IsWeakKacSolution F) (ht : 0 ≤ t) :
    (hw.propagator t ht).Carries (F 0) (F t) := by
  have hi := hF.integrable le_rfl
  have hj := hF.integrable ht
  have hp : PositiveStep t (hi.toL1 _) (hj.toL1 _) := by
    refine ⟨1, F, zero_le_one, hF, ?_, ?_⟩
    · simpa only [one_mul] using hi.coeFn_toL1
    · simpa only [one_mul] using hj.coeFn_toL1
  refine ⟨hi.toL1 _, hi.coeFn_toL1, ?_⟩
  change ⇑(signed_exists hw ht (hi.toL1 _)).choose =ᵐ[volume] F t
  rw [(signed_exists hw ht (hi.toL1 _)).choose_spec.unique hp.signed hw ht]
  exact hj.coeFn_toL1

/-- Restart the solution at any nonnegative time. -/
theorem propagator_carries_between (hw : WeakKacWellPosed N) {F : ℝ → Configuration N → ℝ}
    (hF : IsWeakKacSolution F) {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (hw.propagator (t - s) (sub_nonneg.mpr hst)).Carries (F s) (F t) := by
  simpa only [add_zero, add_sub_cancel] using
    hw.propagator_carries (hF.shift hs) (sub_nonneg.mpr hst)

end WeakKacWellPosed

/-- The Maxwellian contraction needed in Sections 3 and 6 follows from
weak well-posedness and stationarity. No entropy evolution identity is used. -/
theorem IsWeakKacSolution.maxwellian_contraction {N : ℕ} {F : ℝ → Configuration N → ℝ}
    (h : IsWeakKacSolution F) (hw : WeakKacWellPosed N)
    (hM : IsWeakKacSolution (fun _ => tensorDensity (N := N) maxwellian))
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : MaxwellianEntropyContraction (F s) (F t) :=
  (hw.propagator_carries_between h hs hst).maxwellian_contraction
    (hw.propagator_carries hM (sub_nonneg.mpr hst)) (h.nonneg s hs)

end FengWangKac
