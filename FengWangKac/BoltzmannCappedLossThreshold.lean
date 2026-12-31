import FengWangKac.BoltzmannCappedLossTime

/-! # A quantitative multiscale obstruction and a sufficient Cesàro bound -/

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

open LocalMass LocalMass.Interior LocalMass.Kato
open MassTime (radius_pos radius_one twice)
variable {P₂ : ℕ → ℝ → ℝ} {W₂ : ℕ → ℝ}

open Partial Partial.Smoothing

def threshold (b : Angular) (γ : ℝ) := slope γ/(2*b.betaTwo*2^(-γ))

theorem threshold_pos (b : Angular) (hγ : VerySoft γ) : 0 < threshold b γ := by
  have hb := b.second_pos
  exact div_pos (slope_pos hγ) (by positivity)

theorem Bills.necessary (h : Bills u γ s T P₂) (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : γ+ν₀ ≤ -2)
    (hs : s ∈ Ico (0:ℝ) T) (ht : T ∈ singular u)
    (hr : 0 < r) (hh : ∀ᵐ v ∂volume, u s v ≤ r) (n : ℕ) :
    slope γ*n-log r ≤ 2*b.betaTwo*((T-s)*baseCost γ+2^(-γ)*sumCost P₂ s T n) := by
  have he := (h.total hl hs.1 n).necessary hl hb hc hs ht hr (cutoff_pos (radius_pos n) γ) hh
  rwa [log_cutoff hr,h.integral hs.2.le] at he

def Low (b : Angular) (γ : ℝ) (P : ℕ → ℝ → ℝ) (s T : ℝ) :=
  ∃ K < threshold b γ, ∀ N : ℕ, ∃ n ≥ N, sumCost P s T n ≤ K*n

theorem Low.large (h : Low b γ P₂ s T) (r : ℝ) :
    ∃ n : ℕ, 2*b.betaTwo*((T-s)*baseCost γ+2^(-γ)*sumCost P₂ s T n) <
      slope γ*n-log r := by
  obtain ⟨K,hK,hh⟩ := h
  have hp := b.second_pos
  have h₁ : 0 < 2*b.betaTwo*2^(-γ) := by positivity
  have hd := sub_pos.mpr ((lt_div_iff₀' h₁).mp hK)
  obtain ⟨N,hN⟩ := exists_nat_gt
    ((2*b.betaTwo*((T-s)*baseCost γ)+log r)/(slope γ-2*b.betaTwo*2^(-γ)*K))
  obtain ⟨n,hn,hc⟩ := hh N
  have he := (div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr hn))
  exact ⟨n,by linarith only [he,mul_le_mul_of_nonneg_left hc h₁.le]⟩

theorem Bills.test (h : Bills u γ s T P₂) (hl : S.Limit φ u)
    (hs : 0 ≤ s) (ht : s ≤ T) (he : Low b γ P₂ s T) (hr : 0 < r) :
    Test b γ u s T r := by
  obtain ⟨n,hn⟩ := he.large r
  refine ⟨_,cutoff_pos (radius_pos n) γ,_,h.total hl hs n,?_⟩
  rwa [log_cutoff hr,h.integral ht]

theorem Bills.concentration (h : Bills u γ s T P₂) (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : γ+ν₀ ≤ -2)
    (hs : s ∈ Ico (0:ℝ) T) (ht : T ∈ singular u)
    (hh : SliceBound.FiniteHeight (u s)) :
    ∀ K < threshold b γ, ∃ N : ℕ, ∀ n ≥ N, K*n < sumCost P₂ s T n := by
  obtain ⟨r,hr,hh⟩ := hh
  by_contra! he
  obtain ⟨n,hn⟩ := Low.large (show Low b γ P₂ s T from he) (r+1)
  exact hn.not_ge (h.necessary hl hb hc hs ht (by positivity : 0 < r+1)
    (hh.mono fun _ hv => hv.trans (le_add_of_nonneg_right zero_le_one)) n)

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
