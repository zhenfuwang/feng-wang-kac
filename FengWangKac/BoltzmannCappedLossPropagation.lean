import FengWangKac.BoltzmannCappedLossComparison

/-! # A logarithmic obstruction for the clipped potential before any singularity -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CappedLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}

open Partial Partial.Smoothing

theorem choose_speed (ht : s ≤ T) (ha : a < A) :
    ∃ ε > (0:ℝ), a+ε*(T-s) < A := by
  have hh := sub_pos.mpr ha
  have hm : 0 < T-s+1 := add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht) one_pos
  have he := div_pos hh hm
  refine ⟨(A-a)/(T-s+1),he,?_⟩
  linarith only [div_mul_cancel₀ (A-a) hm.ne',he]

theorem Majorant.propagate (h : Majorant u γ M s T Z) (hl : S.Limit φ u)
    (hs : 0 ≤ s) (ht : s ≤ T) (hr : 0 < r) (hM : 0 < M)
    (hh : ∀ᵐ v ∂volume, u s v ≤ r)
    (he : 2*b.betaTwo*(∫ y in Ioc s T, Z y) < log (M/r)) :
    ∀ t ∈ Icc s T, ∀ᵐ v ∂volume, u t v ≤ M := by
  obtain ⟨ε,hε,hε'⟩ := choose_speed ht he
  let H := liftLevel b s r ε Z
  have hm : H T ≤ M := by
    unfold H liftLevel
    rw [intervalIntegral.integral_of_le ht]
    exact ((lt_div_iff₀' hr).mp ((Real.lt_log_iff_exp_lt (div_pos hM hr)).mp hε')).le
  intro t ht'
  have hu := (h.mono hr hε b ht' (right_mem_Icc.mpr ht) ht'.2).trans hm
  have hp : 0 < H t := by unfold H liftLevel; positivity
  have hx := (h.restrict le_rfl ht'.2).comparison hl hs ht'.1 hr hε (H := H) rfl hu
  rw [(tail_zero (hl.density _ hs) hr).mpr hh,zero_div,div_le_iff₀ hp,zero_mul] at hx
  have hz := (tail_zero (hl.density _ (hs.trans ht'.1)) hp).mp
    (le_antisymm hx (tail_nn _ _))
  exact hz.mono fun _ hv => hv.trans hu

theorem Majorant.necessary (h : Majorant u γ M s T Z) (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : γ+ν₀ ≤ -2)
    (hs : s ∈ Ico (0:ℝ) T) (ht : T ∈ singular u)
    (hr : 0 < r) (hM : 0 < M) (hh : ∀ᵐ v ∂volume, u s v ≤ r) :
    log (M/r) ≤ 2*b.betaTwo*(∫ y in Ioc s T, Z y) := by
  by_contra! he
  exact ht.2 ((regular_height_iff hl hb hc ht.1).mpr
    ⟨M,hM.le,h.propagate hl hs.1 hs.2.le hr hM hh he T (right_mem_Icc.mpr hs.2.le)⟩)

/-- It suffices to beat the logarithmic threshold at a single cutoff. -/
def Test (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (s T r : ℝ) :=
  ∃ M > (0:ℝ), ∃ Z, Majorant u γ M s T Z ∧
    2*b.betaTwo*(∫ y in Ioc s T, Z y) < log (M/r)

theorem Test.propagate (h : Test b γ u s T r) (hl : S.Limit φ u)
    (hs : 0 ≤ s) (ht : s ≤ T) (hr : 0 < r) (hh : ∀ᵐ v ∂volume, u s v ≤ r) :
    ∃ M > (0:ℝ), ∀ t ∈ Icc s T, ∀ᵐ v ∂volume, u t v ≤ M := by
  obtain ⟨M,hM,Z,hZ,he⟩ := h
  exact ⟨M,hM,hZ.propagate hl hs ht hr hM hh he⟩

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
