import FengWangKac.BoltzmannBackwardMass
import FengWangKac.BoltzmannHSUpBranch

/-! # An earlier low slice at the scale given by the time integral -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Backward
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}

theorem earlier (hT : 0 < T) (hp : 0 < p₀) (hi : PowerBudget u p₀ T) :
    ∀ᶠ M in atTop, ∃ s ∈ Ioo 0 T, T-s ≤ M^(-p₀) ∧ ∀ᵐ v, u s v ≤ M := by
  have hK := inv_pos.mpr hp
  filter_upwards [eventually_gt_atTop (0:ℝ),hi.small_intervals hT.le hp hK,
    (tendsto_rpow_neg_atTop hp).eventually (gt_mem_nhds hT)] with M hM hm hg
  let r := window p₀ p₀⁻¹ M
  have hr : 0 < r := window_pos hp hK hM
  have hz : 2*r ≤ M^(-p₀) := by
    rw [show r = M^(-p₀) / (2*(p₀*(p₀⁻¹+1/2))) by rfl,← mul_div_assoc,
      div_le_iff₀ (by positivity),mul_add p₀ p₀⁻¹, mul_inv_cancel₀ hp.ne']
    nlinarith only [show 0 < M^(-p₀) * p₀ by positivity]
  have hh : 2*r < T := hz.trans_lt hg
  have hx := hm (T-r) ⟨by change r < T-r; linarith,sub_le_self _ hr.le⟩
  obtain ⟨s,hs,hs'⟩ := Set.not_subset.mp hx
  have hl : T-r-r ≤ s := hs.1
  have hu : s ≤ T-r := hs.2
  have ht : s ∈ Ioo 0 T := ⟨by linarith,by linarith⟩
  exact ⟨s,ht,by linarith,Classical.byContradiction fun h => hs' ⟨Ioo_subset_Icc_self ht,h⟩⟩

open Partial.Peaks

theorem maximum (hf : LogSlice f c C a A L) : ∃ v, height f = f v := by
  have hp := hf.density.pos 0
  obtain ⟨R,hR⟩ := Decay.gaussian_far C hf.bounds.decay hp
  let Z := Metric.closedBall (0 : Velocity) (max R 0)
  have hz : (0 : Velocity) ∈ Z := Metric.mem_closedBall_self (le_max_right _ _)
  obtain ⟨v,hv,hm⟩ := (isCompact_closedBall _ _).exists_isMaxOn
    (show Z.Nonempty from ⟨_,hz⟩) hf.continuous.continuousOn
  refine ⟨v,height_eq hf fun w => ?_⟩
  by_cases hw : w ∈ Z
  · exact hm hw
  have hu : R ≤ ‖w‖ := (le_max_left _ _).trans (le_of_not_ge
    (fun h => hw (by rw [show Z = Metric.closedBall (0 : Velocity) (max R 0) by rfl,
      Metric.mem_closedBall,dist_zero_right]; exact h)))
  exact (hf.bounds.upper w).trans ((hR w hu).trans (hm hz))

end Continuation.Backward
end FengWangKac.Boltzmann
