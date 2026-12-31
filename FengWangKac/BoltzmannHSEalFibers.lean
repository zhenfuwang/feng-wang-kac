import FengWangKac.BoltzmannHSEalTarget
import FengWangKac.BoltzmannHSLCap

/-! # The angular and spatial fibers of a gain event -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

namespace Target

theorem ball (ht : Target x w v r σ) (ha : 0 ≤ dot (incoming (x,w)) σ)
    (hr : 0 < r) : v ∈ closedBall (origin x w σ) (16*r) := by
  have hh := median_bound (speed_nonneg (v,w)) (norm_nonneg (x-w)) (median_lower ha) ht
  rw [Boltzmann.relative_eq,relative] at hh
  rw [mem_closedBall,dist_eq_norm,origin]
  rw [show ∀ z : Velocity, v-(w+z) = v-w-z by intro; abel]
  exact hh.trans (by linarith)

theorem plane (ht : Target x w v r σ) (ha : 0 ≤ dot (incoming (x,w)) σ)
    (hr : 0 < r) : v ∈ slab x (incoming (x,w)) (16*r) := by
  have hh := ht.ball ha hr
  rw [mem_closedBall,dist_eq_norm] at hh
  have hz := abs_real_inner_le_norm (incoming (x,w):Velocity) (v-origin x w σ)
  rw [unit_norm,one_mul] at hz
  change |⟪_,v-x⟫_ℝ| ≤ _
  rw [show v-x = (v-origin x w σ) + (origin x w σ-x) by abel,
    inner_add_right,origin_plane ha,add_zero]
  exact hz.trans hh

theorem cap (ht : Target x w v r σ) (hu : Target x w v r σ₀)
    (ha : 0 ≤ dot (incoming (x,w)) σ) (hr : 0 < r) (hd : 8*r ≤ ‖x-w‖) :
    σ ∈ HSL.cap σ₀ (32*r/‖x-w‖) := by
  let s := speed (v,w)
  let e := incoming (x,w)
  let a := ‖x-w‖ • (incoming (v,w):Velocity)
  have hx : ‖s • (median e σ - median e σ₀)‖ ≤ 4*r := by
    rw [smul_sub]
    refine (norm_sub_le_norm_sub_add_norm_sub _ a _).trans ?_
    rw [norm_sub_rev a]
    exact (add_le_add ht hu).trans_eq (by ring)
  have hy : median e σ - median e σ₀ = (2:ℝ)⁻¹ • ((σ:Velocity)-σ₀) := by
    rw [median,median]
    module
  rw [hy,norm_smul,Real.norm_of_nonneg (show 0 ≤ s from speed_nonneg _),
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)] at hx
  change ‖(σ:Velocity)-σ₀‖ ≤ _
  rw [le_div_iff₀ (by linarith : 0 < ‖x-w‖)]
  have hi : ‖x-w‖/4 ≤ s := (ht.ratio ha hr hd).1
  linarith only [hx,mul_le_mul_of_nonneg_right hi (norm_nonneg ((σ:Velocity)-σ₀))]

end Target

theorem fiber_area (hr : 0 < r) (hd : 32*r ≤ ‖x-w‖) (v : Velocity) :
    ∃ E : Set Direction, MeasurableSet E ∧
      surface.real E ≤ 12*π*(32*r/‖x-w‖)^2 ∧
      (∀ σ, Target x w v r σ → 0 ≤ dot (incoming (x,w)) σ →
        σ ∈ E ∧ v ∈ slab x (incoming (x,w)) (16*r)) := by
  by_cases h : ∃ σ₀, Target x w v r σ₀
  · obtain ⟨σ₀,h₀⟩ := h
    have hd' : 0 < ‖x-w‖ := by linarith
    refine ⟨HSL.cap σ₀ _,HSL.cap_meas _ _,(HSL.cap_area (unit_norm σ₀)
      (show 0 < 32*r/‖x-w‖ by positivity) ((div_le_one hd').mpr hd)).2,?_⟩
    exact fun _ ht ha => ⟨ht.cap h₀ ha hr (by linarith),ht.plane ha hr⟩
  exact ⟨∅,MeasurableSet.empty,by simp; positivity,
    fun σ ht _ => (h ⟨σ,ht⟩).elim⟩

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
