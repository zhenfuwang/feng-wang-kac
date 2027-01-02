import FengWangKac.BoltzmannMassWindowsDuration

/-! # Critical weak time occupation at a single sequence of heights -/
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

def excess (u : ℝ → Velocity → ℝ) (s T κ r A : ℝ) :=
  {z ∈ Ioo s T | ∃ x : Velocity, A*r^κ < ∫ v in closedBall x r, u z v}

def Occupied (u : ℝ → Velocity → ℝ) (s T κ ν a d K : ℝ) :=
  ∃ r ∈ Ioc (0:ℝ) a, ∃ t ≤ T, s ≤ t-d*r^ν/K ∧
    Ioo (t-d*r^ν/K) t ⊆ excess u s T κ r (K/2)

theorem Pulse.occupied (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : a ≤ 1)
    (h : Pulse u s T κ ν d a K) : Occupied u s T κ ν a d K := by
  obtain ⟨r,hr,t,ht,ht₀,_,hv⟩ := h
  refine ⟨r,hr,t,ht,ht₀,?_⟩
  intro z hz
  have h₀ := hs.trans (ht₀.trans hz.1.le)
  obtain ⟨x,hx⟩ := CapMass.exists_peak hl h₀ hr.1 (hr.2.trans ha)
  have hi := hv z hz
  rw [CapMass.path,hx.eq] at hi
  exact ⟨Ioo_subset_Ioo ht₀ ht hz,x,(by linarith only [hi] :
    K/2*r^κ < sample (CapMass.cap r) (u z) x).trans_le (sample_ball (hl.density _ h₀) hr.1 _)⟩

theorem Occupied.cost (hd : 0 < d) (hK : 0 < K)
    (h : Occupied u s T κ ν a d K) :
    ∃ r ∈ Ioc (0:ℝ) a, d*r^ν ≤ K*volume.real (excess u s T κ r (K/2)) := by
  obtain ⟨r,hr,t,_,_,hh⟩ := h
  have hr' := hr.1
  have ht := measureReal_mono (μ:=volume) hh (measure_ne_top_of_subset
    (s:=Ioo s T) (fun _ h => h.1) measure_Ioo_lt_top.ne)
  rw [Real.volume_real_Ioo_of_le (sub_le_self _ (by positivity : 0 ≤ d*r^ν/K)),
    sub_sub_cancel] at ht
  exact ⟨r,hr,(div_le_iff₀' hK).mp ht⟩

theorem singular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) :
    ∃ d > (0:ℝ), ∀ T > (0:ℝ), ¬ Partial.LocallyBounded u T →
      ∀ s ∈ Ico (0:ℝ) T, ∀ a ∈ Ioc (0:ℝ) 1, ∀ᶠ K in atTop,
        Occupied u s T (-γ-ν₀) ν₀ a d K := by
  obtain ⟨d,hd,h⟩ := MassWindows.duration hl hb hc
  refine ⟨d,hd,fun T ht hn s hs a ha => ?_⟩
  filter_upwards [h T ht hn s hs a ha.1] with K hK
  exact hK.occupied hl hs.1 ha.2

end MassWindows
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
