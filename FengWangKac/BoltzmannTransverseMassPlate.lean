import FengWangKac.BoltzmannTransverseMassLocal
import FengWangKac.BoltzmannRibbonPatchPlane

/-! # Bounding the return to a cap by the averaged profile on a thicker strip -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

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
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}

open Kato.InteriorTrace Kato.InteriorTrace.RibbonPatch

theorem local_upper (hf : Density f) (hP : 1 ≤ P) (hr : 0 < r) (hZ : 0 ≤ Z)
    (hz : ∀ v, ‖v-x‖ ≤ 32*P*r → sample (CapMass.cap r) f v ≤ 4^n * Z) (z : Velocity) :
    localBlur f x P r z ≤ 2*(4^n*Z) := by
  by_cases h : z ∈ closedBall (0:Velocity) (4*P*r)
  · rw [localBlur,indicator_of_mem h]
    refine (returned hf hr (by linarith : 2*(r/2) ≤ r) _).trans ?_
    refine mul_le_mul_of_nonneg_left (hz _ ?_) zero_le_two
    rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    linarith only [mem_closedBall_zero_iff.mp h,show 0 ≤ P*r by positivity]
  rw [localBlur,indicator_of_notMem h]
  positivity

theorem plate_subset (hP : 1 ≤ P) (hr : 0 < r) (hj : J ≤ P) (hv : v ∈ plate x e J r) :
    closedBall (x-v) (r/2) ⊆ strip (e:Velocity) (4*P*r) (3*r) := by
  intro z hz
  rw [mem_closedBall,dist_eq_norm] at hz
  have h₁ := hv.1
  rw [mem_closedBall,dist_comm,dist_eq_norm] at h₁
  have h₂ : |⟪(e:Velocity),v-x⟫_ℝ| ≤ 2*r := hv.2
  refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
  · linarith only [hz,h₁,norm_sub_norm_le z (x-v),le_mul_of_one_le_left hr.le hP,
      mul_le_mul_of_nonneg_right hj hr.le,hr]
  change |⟪(e:Velocity),z⟫_ℝ| ≤ 3*r
  have h₃ := abs_real_inner_le_norm (e:Velocity) (z-(x-v))
  rw [unit_norm,one_mul,show z-(x-v) = z+(v-x) by abel,inner_add_right] at h₃
  rw [show z-(x-v) = z+(v-x) by abel] at hz
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₂).2,(abs_le.mp h₃).1],
    by linarith [(abs_le.mp h₂).1,(abs_le.mp h₃).2]⟩

theorem plate_lower (hf : Density f) (hP : 1 ≤ P) (hr : 0 < r) (hj : J ≤ P)
    (x : Velocity) (e : Direction) :
    unitVol*r^3 * (∫ v in plate x e J r, f v) ≤
      ∫ z in strip (e:Velocity) (4*P*r) (3*r), localBlur f x P r z := by
  let Ω := strip (e:Velocity) (4*P*r) (3*r)
  have hΩ : volume Ω ≠ ⊤ := measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne
  obtain ⟨hi,he⟩ := smear hf hΩ x r
  have hh : (∫ z in Ω, localBlur f x P r z) = ∫ z in Ω, blur f x r z :=
    setIntegral_congr_fun (strip_meas _ _ _) fun _ h => indicator_of_mem h.1 _
  rw [hh,he,← integral_indicator (plate_meas x e J r),← integral_const_mul]
  refine integral_mono ((hf.integrable.indicator (plate_meas _ _ _ _)).const_mul _) hi ?_
  intro v
  dsimp only
  by_cases hv : v ∈ plate x e J r
  · rw [indicator_of_mem hv,overlap,inter_eq_self_of_subset_right
      (plate_subset hP hr hj hv),volume_half hr]
  rw [indicator_of_notMem hv,mul_zero]
  exact mul_nonneg measureReal_nonneg (hf.nonneg _)

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
