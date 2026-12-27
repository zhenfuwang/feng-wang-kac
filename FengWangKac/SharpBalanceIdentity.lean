import FengWangKac.SharpBalanceWeak
import FengWangKac.SharpBalanceReference
import FengWangKac.SharpBalanceVariation

/-! # The first marginal entropy balance with exact finite-particle coefficients -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}


theorem identity (h : Frame l L G H p M r f P R A)
    (t : Observable P f g (First.phi g f) D)
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hb : Integrable (fun v => bracket v^8 * g v))
    (hy : ∀ v, Y v = f v • (meanFlux f v + X v)) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    let φ := First.phi g f
    let Z := centeredTerms μ f φ (shiftScore f A)
    Integrable (fun V => Z V * P V) →
    Measurable (drift μ f φ) → Integrable (fun v => drift μ f φ v * g v) →
    Integrable (fun v => column μ f φ v * g v) →
    Integrable (fun v => ⟪φ v,X v⟫_ℝ * g v) →
    First.entropyRate P A g f Y =
      -scale N * ((∫ V, Z V * P V) / N + localForm μ (g+f) φ +
        (∫ v, column μ f φ v * g v)) +
      (∫ v, drift μ f φ v * g v) / N + (∫ v, ⟪φ v,X v⟫_ℝ * g v) := by
  intro μ φ Z iz md id ic ix
  have hw := weak_identity h t (hg.of_le (by simp)) hb iz md id (column_zero h t).1 ic
  have hr := reference_identity h t hg hf hy id ix
  rw [First.entropyRate,hw,hr,scale_eq h.positive]
  unfold Z μ φ
  ring

end FengWangKac.Sharp.Balance
