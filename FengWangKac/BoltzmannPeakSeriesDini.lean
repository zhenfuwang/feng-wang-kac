import FengWangKac.BoltzmannPeakSeriesCover

/-! # A necessary Dini estimate at every singular time with a common window and bound -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace PeakSeries
open Appendix.Regularized LocalMass LocalMass.Interior LocalMass.Kato
open Fisher Fisher.LocalCap
open Higher (basis)
open LogPeak MassTime
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ p q G z₁ z₂ : ℝ} {X₀ : ℕ → Velocity} {V₀ : ℕ → ℝ}

def multiplier (A c : ℝ) := 8*(8/c)^((1-A)⁻¹)

theorem multiplier_pos (hc : 0 < c) (A : ℝ) : 0 < multiplier A c := by
  unfold multiplier
  positivity

theorem interval_cost (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 < κ)
    (h : Propagation u κ ν₀ c) (hc : 0 < c) (ht : T ∈ Partial.singular u)
    (ha : A = -γ-2) (n : ℕ) :
    Expected (volume.restrict (band T (window c ν₀ κ (u T) n)))
      (test A T u) (multiplier A c*massRatio (u T) κ n) := by
  have hf := hl.density T ht.1.le
  have hk' : 0 < κ := by linarith
  have hA : A ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [ha,he,hk,hb.exponent.1],
    by linarith only [ha,S.soft.1]⟩
  have hx := ratio_pos hf hk' n
  rw [multiplier,mul_assoc]
  refine on_band hl A (window_pos hf hk' hc ν₀ n) (by positivity) ?_
  intro t hτ
  obtain ⟨hs,h₁,h₂⟩ := locations hτ
  have hB := level_one hf hk' n
  refine decay hA hc (MassTime.radius_pos n) (one_pos.trans_le hB) (by linarith only [he,ha])
    h₂ ?_
  intro hh
  exact (h.obstruction hl hb (by linarith only [hk,he]) ht (MassTime.radius_pos n)
    hB (level_budget hf hk' n) hs h₁ hh).false

/-- The constants are common to all positive singular times. No hypothesis
on the measure of the singular set is needed. -/
theorem dini (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : γ+ν₀ < -2) :
    ∃ d > (0:ℝ), ∃ K : ℝ, ∀ T ∈ Partial.singular u,
      Expected (volume.restrict (Ioo (max 0 (T-d)) T)) (test (-γ-2) T u) K := by
  let κ := -(γ+ν₀)
  have hk : 2 < κ := by unfold κ; linarith
  have hu : κ+ν₀ < 3 := by unfold κ; linarith only [S.soft.1]
  have hν := hb.exponent.1
  obtain ⟨c,hc,h⟩ := propagate hl hb rfl hk
  let m := multiplier (-γ-2) c
  have hm := multiplier_pos hc (-γ-2)
  refine ⟨c/2,half_pos hc,m*((1-(2:ℝ)^(-(κ-2)))⁻¹+2*(constant (κ/2)*information f)),?_⟩
  intro T ht
  have hf := hl.density T ht.1.le
  have hk' : 0 < κ := by linarith
  have he := uniform hl hk (by linarith) ht.1.le
  have hh := countable (test_meas hl (-γ-2) T) (test_nn _ _ _)
    (fun i => mul_nonneg hm.le (ratio_pos hf hk' i).le) (he.1.mul_left m)
    (bands hf hk' hc hν hu T) (interval_cost hl hb rfl hk h hc ht rfl)
  refine hh.trans ?_
  rw [he.1.tsum_mul_left]
  exact mul_le_mul_of_nonneg_left he.2 hm.le

end PeakSeries
end FengWangKac.Boltzmann.Continuation.Viscosity
