import FengWangKac.HighEnergy

/-!
# Entropy contraction for a positive linear propagator

The propagator acts on L¹ classes of signed densities. A positive,
mass-preserving operator decreases relative entropy when applied to both
arguments. For the Landau master equation the reference is the stationary
Maxwellian product. The argument uses countably many supporting lines, so
the exceptional null set is independent of their slope.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

abbrev ConfigurationL1 (N : ℕ) := Configuration N →₁[volume] ℝ

/-- A positive linear map on densities that preserves total mass. -/
structure MarkovOperator (N : ℕ) where
  op : ConfigurationL1 N →ₗ[ℝ] ConfigurationL1 N
  positive : ∀ f, (∀ᵐ V ∂volume, 0 ≤ f V) → ∀ᵐ V ∂volume, 0 ≤ op f V
  mass : ∀ f, (∫ V, op f V) = ∫ V, f V

namespace MarkovOperator

variable {N : ℕ} {P : MarkovOperator N}
variable {F G H X Y Z : Configuration N → ℝ}

/-- Transport of two chosen representatives, with equality almost everywhere. -/
def Carries (P : MarkovOperator N) (F X : Configuration N → ℝ) : Prop :=
  ∃ f : ConfigurationL1 N, ⇑f =ᵐ[volume] F ∧ ⇑(P.op f) =ᵐ[volume] X

theorem exists_output (P : MarkovOperator N) (hF : Integrable F) :
    ∃ X, P.Carries F X :=
  ⟨_, hF.toL1 F, hF.coeFn_toL1, Filter.EventuallyEq.rfl⟩

theorem Carries.input_integrable (h : P.Carries F X) : Integrable F := by
  obtain ⟨f, hf, _⟩ := h
  exact (L1.integrable_coeFn f).congr hf

theorem Carries.output_integrable (h : P.Carries F X) : Integrable X := by
  obtain ⟨f, _, hX⟩ := h
  exact (L1.integrable_coeFn (P.op f)).congr hX

theorem Carries.mass (h : P.Carries F X) : (∫ V, X V) = ∫ V, F V := by
  obtain ⟨f, hf, hX⟩ := h
  rw [← integral_congr_ae hX, P.mass, integral_congr_ae hf]

theorem Carries.nonneg (h : P.Carries F X) (hF : ∀ᵐ V ∂volume, 0 ≤ F V) :
    ∀ᵐ V ∂volume, 0 ≤ X V := by
  obtain ⟨f, hf, hX⟩ := h
  have hp : ∀ᵐ V ∂volume, 0 ≤ f V := by
    filter_upwards [hf, hF] with V hv h₀
    exact h₀.trans_eq hv.symm
  filter_upwards [hX, P.positive f hp] with V hv h₀
  exact h₀.trans_eq hv

theorem Carries.smul (h : P.Carries F X) (a : ℝ) :
    P.Carries (fun V => a * F V) (fun V => a * X V) := by
  obtain ⟨f, hf, hX⟩ := h
  refine ⟨a • f, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul a f, hf] with V he hv
    simp only [he, Pi.smul_apply, smul_eq_mul, hv]
  · rw [map_smul]
    filter_upwards [Lp.coeFn_smul a (P.op f), hX] with V he hv
    simp only [he, Pi.smul_apply, smul_eq_mul, hv]

theorem Carries.sub (h : P.Carries F X) (k : P.Carries G Y) :
    P.Carries (fun V => F V - G V) (fun V => X V - Y V) := by
  obtain ⟨f, hf, hX⟩ := h
  obtain ⟨g, hg, hY⟩ := k
  refine ⟨f - g, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub f g, hf, hg] with V he hv hw
    simp only [he, Pi.sub_apply, hv, hw]
  · rw [map_sub]
    filter_upwards [Lp.coeFn_sub (P.op f) (P.op g), hX, hY] with V he hv hw
    simp only [he, Pi.sub_apply, hv, hw]

theorem Carries.mono (h : P.Carries F X) (k : P.Carries G Y) (hle : F ≤ᵐ[volume] G) :
    X ≤ᵐ[volume] Y :=
  ((k.sub h).nonneg (hle.mono fun _ hv => sub_nonneg.mpr hv)).mono fun _ hv => sub_nonneg.mp hv

/-- Take rational parameters first, then extend by continuity after removing
the common exceptional set. This permits a parameter chosen separately at
each output configuration. -/
theorem Carries.support {a b : ℝ → ℝ} (h : P.Carries F X) (k : P.Carries G Y)
    (m : P.Carries H Z) (ha : Continuous a) (hb : Continuous b)
    (hline : ∀ t, (fun V => a t * F V - b t * G V) ≤ᵐ[volume] H) :
    ∀ᵐ V ∂volume, ∀ t, a t * X V - b t * Y V ≤ Z V := by
  have hq (q : ℚ) : ∀ᵐ V ∂volume, a q * X V - b q * Y V ≤ Z V :=
    ((h.smul (a q)).sub (k.smul (b q))).mono m (hline q)
  filter_upwards [ae_all_iff.mpr hq] with V hv t
  refine Rat.denseRange_cast.induction_on t ?_ hv
  exact isClosed_le ((ha.mul continuous_const).sub (hb.mul continuous_const)) continuous_const

private theorem entropy_support {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (a : ℝ) :
    (a + 1) * x - exp a * y ≤ x * log (x / y) := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using (mul_pos (exp_pos a) hy).le
  have h := mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (div_pos (mul_pos (exp_pos a) hy) hx)) hx.le
  rw [log_div (mul_pos (exp_pos a) hy).ne' hx.ne', log_mul (exp_pos a).ne' hy.ne',
    log_exp, sub_mul (exp a * y / x), div_mul_cancel₀ _ hx.ne'] at h
  rw [log_div hx.ne' hy.ne']
  linarith

private theorem entropy_le_of_support {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (h : ∀ a : ℝ, (a + 1) * x - exp a * y ≤ z) : x * log (x / y) ≤ z := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [zero_mul]
    by_contra! hz
    have hp : 0 < (-z / 2) / y := div_pos (by linarith) hy
    specialize h (log ((-z / 2) / y))
    rw [mul_zero, exp_log hp, div_mul_cancel₀ _ hy.ne'] at h
    linarith
  · specialize h (log (x / y))
    rw [exp_log (div_pos hx hy), div_mul_cancel₀ _ hy.ne'] at h
    linarith

/-- Pointwise data processing in relative entropy. The image `Z` of the
initial entropy integrand need not be nonnegative. -/
theorem Carries.entropy_le (h : P.Carries F X) (k : P.Carries G Y)
    (m : P.Carries (entropyDensity F G) Z)
    (hF : ∀ᵐ V ∂volume, 0 ≤ F V) (hG : ∀ᵐ V ∂volume, 0 < G V)
    (hY : ∀ᵐ V ∂volume, 0 < Y V) :
    entropyDensity X Y ≤ᵐ[volume] Z := by
  have lines := h.support k m (a := fun t => t + 1) (b := exp)
    (continuous_id'.add continuous_const) continuous_exp (fun t => by
      filter_upwards [hF, hG] with V hv hw
      exact entropy_support hv hw t)
  filter_upwards [lines, h.nonneg hF, hY] with V h₀ hx hy
  exact entropy_le_of_support hx hy h₀

/-- Integrating the pointwise bound gives data processing and propagates
finiteness of the relative entropy. Unit masses are unnecessary. -/
theorem Carries.entropy_contraction (h : P.Carries F X) (k : P.Carries G Y)
    (hF : ∀ᵐ V ∂volume, 0 ≤ F V) (hG : ∀ᵐ V ∂volume, 0 < G V)
    (hY : ∀ᵐ V ∂volume, 0 < Y V) (hi : Integrable (entropyDensity F G)) :
    Integrable (entropyDensity X Y) ∧ normalizedEntropy X Y ≤ normalizedEntropy F G := by
  obtain ⟨Z, m⟩ := P.exists_output hi
  have upper := h.entropy_le k m hF hG hY
  have lower : (X - Y) ≤ᵐ[volume] entropyDensity X Y := by
    filter_upwards [h.nonneg hF, hY] with V hx hy
    simpa only [zero_add, one_mul, exp_zero, Pi.sub_apply, entropyDensity] using
      entropy_support hx hy 0
  have hm : AEStronglyMeasurable (entropyDensity X Y) volume :=
    (h.output_integrable.aemeasurable.mul
      (h.output_integrable.aemeasurable.div k.output_integrable.aemeasurable).log).aestronglyMeasurable
  have iH := integrable_of_le_of_le hm lower upper
    (h.output_integrable.sub k.output_integrable) m.output_integrable
  have hle := (integral_mono_ae iH m.output_integrable upper).trans_eq m.mass
  exact ⟨iH, mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Nat.cast_nonneg _))⟩

/-- Stationarity of the Maxwellian product is the only extra condition for
the contraction used in Sections 3 and 6. -/
theorem Carries.maxwellian_contraction (h : P.Carries F X)
    (hM : P.Carries (tensorDensity maxwellian) (tensorDensity maxwellian))
    (hF : ∀ᵐ V ∂volume, 0 ≤ F V) : MaxwellianEntropyContraction F X :=
  h.entropy_contraction hM hF (ae_of_all _ (tensorDensity_pos maxwellian_pos))
    (ae_of_all _ (tensorDensity_pos maxwellian_pos))

end MarkovOperator

/-- A two-parameter family acting on L¹ densities, with the Maxwellian
product stationary. All times in the evolution identities are nonnegative. -/
structure MarkovEvolution (N : ℕ) where
  transition : ℝ → ℝ → MarkovOperator N
  identity : ∀ t, 0 ≤ t → ∀ f, (transition t t).op f = f
  compose : ∀ s t u, 0 ≤ s → s ≤ t → t ≤ u → ∀ f,
    (transition s u).op f = (transition t u).op ((transition s t).op f)
  stationary : ∀ s t, 0 ≤ s → s ≤ t →
    (transition s t).Carries (tensorDensity maxwellian) (tensorDensity maxwellian)

namespace MarkovEvolution

variable {N : ℕ} {P : MarkovEvolution N} {F : ℝ → Configuration N → ℝ}

/-- A density trajectory follows the propagator from time zero. -/
def Evolves (P : MarkovEvolution N) (F : ℝ → Configuration N → ℝ) : Prop :=
  ∀ t, 0 ≤ t → (P.transition 0 t).Carries (F 0) (F t)

/-- The evolution law upgrades transport from time zero to any ordered pair
of times. Representatives at time zero may differ on a null set. -/
theorem Evolves.carries (h : P.Evolves F) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (P.transition s t).Carries (F s) (F t) := by
  obtain ⟨x, hx, hs'⟩ := h s hs
  obtain ⟨y, hy, ht'⟩ := h t (hs.trans hst)
  have hxy : x = y := Lp.ext (hx.trans hy.symm)
  refine ⟨_, hs', ?_⟩
  rw [← P.compose 0 s t le_rfl hs hst, hxy]
  exact ht'

theorem Evolves.maxwellian_contraction (h : P.Evolves F)
    (h₀ : ∀ᵐ V ∂volume, 0 ≤ F 0 V) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    MaxwellianEntropyContraction (F s) (F t) :=
  (h.carries hs hst).maxwellian_contraction (P.stationary s t hs hst) ((h s hs).nonneg h₀)

end MarkovEvolution
end FengWangKac
