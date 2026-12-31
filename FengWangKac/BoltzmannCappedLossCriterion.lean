import FengWangKac.BoltzmannCappedLossObservable

/-! # A test involving only the maximal masses of velocity balls -/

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

def Check (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (T : ℝ) :=
  ∃ s ∈ Ico (0:ℝ) T, Low b γ (charge u γ) s T

theorem Bills.lower (h : Bills u γ s T P₂) (hl : S.Limit φ u) (hs : 0 ≤ s)
    (n : ℕ) : sumCost (charge u γ) s T n ≤ sumCost P₂ s T n := by
  apply Finset.sum_le_sum
  intro i _
  refine integral_mono_ae ((bills hl hs T).integrable i).integrable
    (h.integrable i).integrable ?_
  filter_upwards [h.mass i] with y hy
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (radius_pos i) (-γ))).mpr (most_le hy)

theorem check_iff (hl : S.Limit φ u) :
    Check b γ u T ↔ LeftTest b γ u T := by
  constructor
  · rintro ⟨s,hs,h⟩
    exact ⟨s,hs,_,bills hl hs.1 T,h⟩
  rintro ⟨s,hs,P,hP,K,hK,he⟩
  refine ⟨s,hs,K,hK,fun N => ?_⟩
  obtain ⟨n,hn,hh⟩ := he N
  exact ⟨n,hn,(hP.lower hl hs.1 n).trans hh⟩

theorem check_global (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ ≤ -2) :
    (∀ T > 0, Check b γ u T) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  simp_rw [check_iff hl]
  exact left_iff hl hf hb hg hd hc

theorem check_chaos (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ ≤ -2)
    (h : ∀ T > 0, Check b γ u T) :
    UniformChaos (particles hf.slice hb.folded S.soft) u :=
  left_chaos hl hf hb hg hd hc (fun _ ht => (check_iff hl).mp (h _ ht))

theorem forced (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ ≤ -2)
    (ht : FiniteLife b γ f T) (hs : s ∈ Ico (0:ℝ) T) :
    ∀ K < threshold b γ, ∃ N : ℕ, ∀ n ≥ N, K*n < sumCost (charge u γ) s T n :=
  first_concentration hl hf hb hg hd hc ht hs (bills hl hs.1 T)

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
