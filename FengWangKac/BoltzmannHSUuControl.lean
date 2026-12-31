import FengWangKac.BoltzmannHSUuLogarithm

/-! # Uniform domination for variable logarithmic tests -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P N G Z V σ d₀ p q τ₀ η₀ : ℝ}
variable {t Λ I : ℝ} {X₀ : Spin}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
open Fisher Fisher.Temporal
variable {K₀ D₀ : ℝ} {f₀ f₁ g₀ g₁ ψ : Velocity → ℝ} {W : Rate}
theorem first_ae {p : Velocity → Prop} (W : Rate) (hp : ∀ᵐ v ∂volume, p v) :
    ∀ᵐ x ∂W.law, p (before x).1 := by
  have ht : Measure.QuasiMeasurePreserving (fun x : Event => (before x).1) events volume :=
    Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst
  exact (show W.law ≪ events from withDensity_absolutelyContinuous _ _).ae_le (ht.ae hp)

structure Controls (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (K : ℝ) : Prop where
  pos : 0 < K
  variation : ∀ ⦃t⦄, 0 ≤ t → Expected (full b γ).law (fun x => |difference (u t) x|) K
  quartic : ∀ ⦃t⦄, 0 ≤ t → Expected (full b γ).law (tested (u t) StrongLimit.quartic) K
  dual : ∀ ⦃t⦄, 0 ≤ t → ∀ ⦃g⦄, Dual.Admissible g →
    Expected (full b γ).law (tested (u t) g) K
  cross : ∀ ⦃t s⦄, 0 ≤ t → 0 ≤ s → Expected (full b γ).law (tested (u t) (u s)) K

theorem admissible_scale (hf : Density f) (hB : Expected volume (fun v => f v^3) B)
    (hK : 0 < K) (hk : B ≤ K^3) : Dual.Admissible (fun v => K⁻¹ * f v) := by
  refine ⟨measurable_const.mul hf.measurable,fun v =>
    mul_nonneg (inv_nonneg.mpr hK.le) (hf.nonneg v),?_⟩
  simp_rw [mul_pow]
  refine (hB.scale (show 0 ≤ K⁻¹ ^ 3 by positivity)).trans ?_
  rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
  exact hk

theorem controls (h : S.Limit φ u) : ∃ K, Controls b γ u K := by
  obtain ⟨K,hK,hq⟩ := quartic_bound h
  let M := |cubicCap f|+1
  have hm : 0 < M := by dsimp [M]; positivity
  have hb : cubicCap f ≤ M^3 := (le_abs_self _).trans
    ((le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (show 1 ≤ M by dsimp [M]; linarith [abs_nonneg (cubicCap f)]) (by norm_num)))
  let J := fluxPrice b γ f
  let D := dualPrice b γ f
  refine ⟨K + |J| + |D| + M*|D|,?_⟩
  constructor
  · positivity
  · exact fun t ht => (h.flux_bound ht).trans (show J ≤ _ by
      linarith [le_abs_self J,abs_nonneg D,mul_nonneg hm.le (abs_nonneg D)])
  · exact fun t ht => (hq t ht).trans (by
      linarith [abs_nonneg J,abs_nonneg D,mul_nonneg hm.le (abs_nonneg D)])
  · exact fun t ht _ hg => (h.dual ht hg).trans (show D ≤ _ by
      linarith [abs_nonneg J,le_abs_self D,mul_nonneg hm.le (abs_nonneg D)])
  intro t s ht hs
  have hh := (h.dual ht (admissible_scale (h.density s hs) (h.cubic hs) hm hb)).scale hm.le
  refine Expected.trans ?_ (show M*D ≤ _ by
    linarith [abs_nonneg J,abs_nonneg D,mul_le_mul_of_nonneg_left (le_abs_self D) hm.le])
  convert hh using 1
  funext x
  unfold tested
  field_simp

end FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
