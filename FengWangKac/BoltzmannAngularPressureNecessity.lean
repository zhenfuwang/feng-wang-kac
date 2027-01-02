import FengWangKac.BoltzmannAngularPressureScale
import FengWangKac.BoltzmannCapMassClassical
import FengWangKac.BoltzmannRibbonPatchPlaneCriterion

/-! # Critical ball control and angular pressure near a regular time -/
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
namespace AngularPressure
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}

def Test (u : ℝ → Velocity → ℝ) (T κ : ℝ) :=
  ∃ s ∈ Ico (0:ℝ) T, ∃ K ≥ (1:ℝ),
    (∀ t ∈ Icc s T, Mass (u t) κ K) ∧ Cones u s T κ

theorem test_of_bounded (hl : S.Limit φ u) (ht : 0 < T)
    (hk : 0 < κ) (hk' : κ < 3) (h : Partial.LocallyBounded u T) :
    Test u T κ := by
  obtain ⟨δ,hδ,M,hM,hh⟩ := h
  obtain ⟨s,hs,ht'⟩ := exists_between (max_lt ht (sub_lt_self T hδ))
  have hs' := le_trans (le_max_left _ _) hs.le
  let U := π*4/3*(M+3/(π*4))
  have hu : 1 ≤ U := by
    unfold U
    rw [mul_add,show π*4/3 * (3/(π*4)) = 1 by field_simp]
    exact le_add_of_nonneg_left (by positivity)
  have hg (t : ℝ) (ht₁ : t ∈ Icc s T) (j : ℝ) (hj : j ≤ 3) :
      CapMass.Growth (u t) 0 U j := by
    have ht₂ : t ∈ ball T δ := by
      rw [mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [le_max_right (0:ℝ) (T-δ),ht₁.1,ht₁.2]
    apply CapMass.of_bounded (hl.density _ (hs'.trans ht₁.1)) _ (by positivity) hj
    exact (hh t ht₂).mono fun _ h₀ => h₀.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨s,⟨hs',ht'⟩,128*U,by linarith,?_,?_⟩
  · intro t ht₁
    have hf := hl.density t (hs'.trans ht₁.1)
    exact ⟨hf,by linarith,fun r hr x => (hg t ht₁ _ hk'.le).ball hf hu hk x r hr hr.le⟩
  intro ε hε
  refine ⟨1,one_pos,fun θ hθ => ⟨CapMass.budget U 3 κ,(CapMass.budget_pos hu hk').le,fun R hR => ?_⟩⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht₁
  intro x e
  have hf := hl.density t (hs'.trans ht₁.1.le)
  have hh₁ := (hg t (Ioc_subset_Icc_self ht₁) 3 le_rfl).ball hf hu (by norm_num) x
  have hi := outer_cost (r := min R 1)
    (fun d h₁ _ => hh₁ _ h₁ h₁.le) hf (by positivity) hk hk'
    (lt_min hR one_pos) (min_le_right _ _) (min_le_left _ _)
  have hn := outer_nonneg hf x κ R
  refine (setIntegral_le_integral hi.integrable (ae_of_all _ hn)).trans
    (hi.le.trans (le_add_of_nonneg_left (mul_nonneg ?_ (integral_nonneg hn))))
  have hθ₀ := hθ.1
  positivity

end AngularPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
