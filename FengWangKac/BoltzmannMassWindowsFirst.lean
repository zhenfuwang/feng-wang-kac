import FengWangKac.BoltzmannMassWindowsExclude

/-! # Selecting an outermost violating radius on the expanding time intervals -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace MassWindows
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed
open MixedDensity FisherRate RibbonPatch Superlevel
open RadialPressure (MassTest)

open LocalFisher LossWindow Appendix.Regularized

def violation (u : ℝ → Velocity → ℝ) (τ T κ ν K : ℝ) :=
  {r : ℝ | 0 < r ∧ ∃ t ∈ Icc (τ-r^ν) T, 0 ≤ t ∧ K*r^κ < CapMass.path u r t}

theorem small (hl : S.Limit φ u) (hk : 0 < κ) (ha : 0 < a) (hK : 1/a^κ ≤ K)
    (h : r ∈ violation u τ T κ ν K) : r < a := by
  obtain ⟨hr,t,_,ht,h⟩ := h
  by_contra! he
  have hk' : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hb := ((div_le_iff₀ (by positivity)).mp hK).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le he hk.le) hk'.le)
  exact h.not_ge (CapMass.peak_le fun x => (le_abs_self _).trans
    ((sample_unit (hl.density t ht) (probe_cap hr) x).trans hb))

theorem witness (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : τ ∈ Ico (0:ℝ) T)
    (h : ¬ Partial.LocallyBounded u T) (hK : 1 ≤ K) :
    (violation u τ T (-γ-ν₀) ν₀ K).Nonempty := by
  by_contra hs
  apply h
  refine Landing.regular hl hb hc ht (K:=128*K) ?_
  intro t h₁
  have ht₀ := ht.1.trans h₁.1
  have hf := hl.density t ht₀
  refine ⟨hf,by linarith,fun r hr x => (peak_ball hf hr x).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_not_gt fun hh => hs ?_) (by norm_num)
  exact ⟨r,hr,t,⟨(sub_le_self _ (by positivity)).trans h₁.1,h₁.2⟩,ht₀,hh⟩

theorem select (h : (violation u τ T κ ν K).Nonempty)
    (ha : ∀ r ∈ violation u τ T κ ν K, r < a) :
    ∃ r ∈ violation u τ T κ ν K, ∀ R ≥ 2*r, R ∉ violation u τ T κ ν K := by
  let V := violation u τ T κ ν K
  have hb : BddAbove V := ⟨a,fun r hr => (ha r hr).le⟩
  obtain ⟨ρ,hρ⟩ := h
  have hp : 0 < sSup V := lt_of_lt_of_le hρ.1 (le_csSup hb hρ)
  obtain ⟨r,hr,hh⟩ := exists_lt_of_lt_csSup (show V.Nonempty from ⟨ρ,hρ⟩) (show sSup V/2 < sSup V by linarith)
  exact ⟨r,hr,fun R hR hR' => (not_le_of_gt (by linarith : sSup V < R)) (le_csSup hb hR')⟩

end MassWindows
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
