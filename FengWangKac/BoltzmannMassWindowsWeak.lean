import FengWangKac.BoltzmannMassWindowsGrid

/-! # A liminf criterion for weak time control of critical ball masses -/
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

def Rare (u : ℝ → Velocity → ℝ) (T κ ν : ℝ) :=
  ∃ s ∈ Ico (0:ℝ) T, ∃ a ∈ Ioc (0:ℝ) 1, ∃ B ≥ (1:ℝ), ∃ E : Set ℝ, Grid E a B ∧
    ∀ ε > (0:ℝ), ∃ᶠ A in atTop, ∀ R ∈ E, 0 < R →
      A*volume.real (excess u s T κ R A) ≤ ε*R^ν

theorem rare_of_mass (h : MassTest u T κ) (ν : ℝ) : Rare u T κ ν := by
  obtain ⟨s,hs,K,hK,hm⟩ := h
  refine ⟨s,hs,1,⟨one_pos,le_rfl⟩,1,le_rfl,univ,fun r _ =>
    ⟨r,mem_univ _,le_rfl,by simp⟩,fun ε hε => ?_⟩
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop K] with A hA
  intro R _ hR
  have hh : excess u s T κ R A = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro z ⟨hz,x,hx⟩
    exact hx.not_ge (((hm z (Ioo_subset_Icc_self hz)).ball R hR x).trans
      (mul_le_mul_of_nonneg_right hA (by positivity)))
  rw [hh,measureReal_empty,mul_zero]
  positivity

theorem rare_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    Rare u T (-γ-ν₀) ν₀ ↔ Partial.LocallyBounded u T := by
  refine ⟨?_,fun h => rare_of_mass ((Landing.criterion hl hb hc ht).mpr h) _⟩
  rintro ⟨s,hs,a,ha,B,hB,E,hg,h⟩
  by_contra hn
  obtain ⟨d,hd,hh⟩ := MassWindows.singular hl hb hc
  obtain ⟨K₀,h₀⟩ := eventually_atTop.1 (hh T ht hn s hs a ha)
  let L := 2*B^(-γ-ν₀)
  have hL : 0 < L := by unfold L;positivity
  have hp : 0 < B^ν₀ := by positivity
  obtain ⟨A,⟨hA,hA'⟩,h₁⟩ := (((h (d/(2*L*B^ν₀)) (by positivity)).and_eventually
    ((eventually_gt_atTop (0:ℝ)).and (eventually_ge_atTop (K₀/L)))).mono
    (fun _ hv => And.intro hv.2 hv.1)).exists
  obtain ⟨R,hR,hr,h₂⟩ := (h₀ (A*L) ((div_le_iff₀ hL).mp hA')).grid hl hs.1 hd
    (mul_pos hA hL) hB (by linarith) hb.exponent.1 hg
  rw [show A*L/(2*B^(-γ-ν₀)) = A from mul_div_cancel_right₀ _ hL.ne'] at h₂
  have h₃ := h₁ _ hR hr
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h₃
  linarith only [h₂,h₃,mul_pos hd (Real.rpow_pos_of_pos hr ν₀)]

end MassWindows
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
