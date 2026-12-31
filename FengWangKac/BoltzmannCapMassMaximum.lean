import FengWangKac.BoltzmannCapMassFlux

/-! # Attainment and localization of the maximum over all velocities -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

def peak (f : Velocity → ℝ) (r : ℝ) := sSup (Set.range (sample (cap r) f))

theorem AtPeak.eq (hx : AtPeak f r x) : peak f r = sample (cap r) f x :=
  (show IsGreatest (Set.range (sample (cap r) f)) (sample (cap r) f x) from
    ⟨mem_range_self _,by rintro _ ⟨y,rfl⟩; exact hx y⟩).csSup_eq

theorem position_cost (hf : Density f) (hr : 0 < r) (hu : r ≤ 1)
    (hm : Expected volume (Relaxation.weight n f) M) (x : Velocity) :
    (1+‖x‖)^n * sample (cap r) f x ≤ 3^n * M := by
  rw [sample,← integral_const_mul]
  refine (integral_mono (((probe_cap hr).int hf x).const_mul _)
    (hm.integrable.const_mul ((3:ℝ)^n)) ?_).trans
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hm.le (by positivity))
  intro v
  dsimp only
  rw [Relaxation.weight,← mul_assoc,← mul_assoc,← mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (hf.nonneg v)
  rcases le_total r ‖v-x‖ with hv|hv
  · rw [cap_zero hr hv,mul_zero]
    exact pow_nonneg (mul_nonneg (by norm_num) (bracket_pos _).le) _
  have ht : ‖x‖ ≤ ‖v-x‖+‖v‖ := by
    rw [norm_sub_rev]
    exact norm_le_norm_sub_add _ _
  refine (mul_le_of_le_one_right (by positivity) (cap_mem _ _).2).trans ?_
  exact pow_le_pow_left₀ (by positivity) (by linarith [norm_le_bracket v,bracket_ge_one v]) _

theorem exists_peak (hl : S.Limit φ u) (ht : 0 ≤ t) (hr : 0 < r) (hu : r ≤ 1) :
    ∃ x, AtPeak (u t) r x := by
  let W := sample (cap r) (u t)
  have hf := hl.density t ht
  by_cases h : ∃ y, 0 < W y
  · obtain ⟨y,hy⟩ := h
    obtain ⟨M,hM,hm⟩ := hl.moment 1 (by norm_num)
    let R := max ‖y‖ (3*M/W y)
    obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:Velocity) R).exists_isMaxOn
      (show (closedBall (0:Velocity) R).Nonempty from
        ⟨y,mem_closedBall.mpr (by rw [dist_zero_right]; exact le_max_left _ _)⟩)
      ((probe_cap hr).sample_cont hf).continuousOn
    refine ⟨x,fun z => ?_⟩
    by_cases hz : ‖z‖ ≤ R
    · exact hx (mem_closedBall.mpr (by rwa [dist_zero_right]))
    have hy' := hx (show y ∈ closedBall (0:Velocity) R from
      mem_closedBall.mpr (by rw [dist_zero_right]; exact le_max_left _ _))
    refine le_trans ?_ hy'
    have h₁ := position_cost hf hr hu (hm t ht) z
    rw [pow_one,pow_one] at h₁
    have h₂ := (div_le_iff₀ hy).mp ((le_max_right ‖y‖ (3*M/W y)).trans (le_of_not_ge hz))
    apply le_of_mul_le_mul_left _ (show 0 < 1+‖z‖ by positivity)
    exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      hy.le))
  push_neg at h
  exact ⟨0,fun y => (h y).trans (cap_nonneg hf r 0)⟩

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
