import FengWangKac.BoltzmannApproxCapsGain
import FengWangKac.BoltzmannSuperlevelGrowth

/-! # Uniform collision frequencies from a fixed tolerance against bounded profiles -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace ApproximationCaps
open CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {b₁ b' : Angular} {β₁ : ℝ → ℝ} {ν₁ l₁ D₁ c₁ C₁ G₁ N₁ j₁ θ₁ : ℝ}
variable {π₁ : CapMass.Powers κ ν₀ j} {π₂ : CapMass.Powers κ ν₁ j}

theorem frequency (hf : Density f) (hγ : VerySoft γ) (he : γ ≤ γ') (hγ' : VerySoft γ')
    (h : Expected volume (fun w => ‖w-v‖^γ * f w) P) :
    Continuation.loss γ' f v ≤ P+1 := by
  have h₁ : Expected volume f 1 := ⟨hf.integrable,hf.mass.le⟩
  have ht : Expected volume (fun w => ‖w-v‖^γ' * f w) (P+1) := by
    have hm := hf.measurable
    refine (h.add h₁).mono (by fun_prop)
      (fun w => mul_nonneg (by positivity) (hf.nonneg _)) fun w => ?_
    by_cases hw : w = v
    · subst w
      simpa [Real.zero_rpow (show γ' ≠ 0 by linarith [hγ'.2]),
        Real.zero_rpow (show γ ≠ 0 by linarith [hγ.2])] using hf.nonneg v
    have h₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
    rcases le_total ‖w-v‖ 1 with hu | hu
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge h₀ hu he) (hf.nonneg w)) (hf.nonneg w)
    exact le_add_of_nonneg_of_le (by have := hf.nonneg w; positivity)
      (mul_le_of_le_one_left (hf.nonneg w) (Real.rpow_le_one_of_one_le_of_nonpos hu hγ'.nonpos))
  have hi : Expected (powerLaw γ') (fun z => f (v-z)) (P+1) := by
    rw [powerLaw_expected]
    have he : (fun z : Velocity => ‖z‖^γ' * f (v-z)) =
        fun z => ‖(v-z)-v‖^γ' * f (v-z) := by
      funext z
      rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    rw [he]
    exact ⟨(integrable_comp_sub_left _ v).mpr ht.integrable,
      (integral_sub_left_eq_self (fun w => ‖w-v‖^γ' * f w) volume v).trans_le ht.le⟩
  exact (spinLaw_expected γ' 0 (hf.measurable.comp (measurable_const.sub measurable_id)) hi).le

def Close (f : Velocity → ℝ) (K ε : ℝ) :=
  ∃ g, Density g ∧ (∀ᵐ v ∂volume, g v ≤ K) ∧ velocityL1 f g ≤ ε

theorem loss_bound (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hK : 0 ≤ K) (hd : 0 < d) :
    ∃ ε > (0:ℝ), ∃ P > (0:ℝ), ∀ i, share S i ∈ Ioc (0:ℝ) (1/2) →
      ∀ T ≥ d, (∀ t ∈ Icc (T-d) T, Close (S.path i t) K ε) →
        ∀ v, Continuation.loss (exponent γ i) (S.path i T) v ≤ P := by
  have hc : -γ < 3 := by linarith [S.soft.1]
  obtain ⟨j,hj,hj'⟩ := exists_between hc
  have hh := gain S hb hu (le_add_of_nonneg_left (by positivity : 0 ≤ π*4/3*K)) hc ⟨hj,hj'⟩ hd
  obtain ⟨a,ha,hw⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and hh).exists
  have hP := CapMass.budget_pos (le_max_right (a^j)⁻¹ 1) hj
  refine ⟨a^(3:ℝ),Real.rpow_pos_of_pos ha.1 _,_,add_pos hP zero_lt_one,fun i hi T hT h v => ?_⟩
  refine frequency (S.densities i (hd.le.trans hT)) S.soft (exponent_range S.below i).1.le
    (S.kinetic i) (Superlevel.loss_bound (S.densities i (hd.le.trans hT)) S.soft hj
      (hw i hi T hT ?_) v)
  intro t ht
  obtain ⟨g,hg,hg',he⟩ := h t ht
  exact TailRegularity.above (S.densities i ((sub_nonneg.mpr hT).trans ht.1)) hg
    (CapMass.of_bounded hg hg' hK le_rfl) (by norm_num) ha.1 he

end ApproximationCaps
end FengWangKac.Boltzmann.Continuation.Viscosity
