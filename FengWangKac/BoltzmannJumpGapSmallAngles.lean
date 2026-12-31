import FengWangKac.BoltzmannJumpGapRemainder
import FengWangKac.BoltzmannRelaxationMask

/-! # Vanishing angular deficit for a folded kernel positive almost everywhere -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

def width (m : ℕ) : ℝ := 1/((m:ℝ)+1)
def missed (b : Angular) (m : ℕ) (x : ℝ) :=
  if |x| ≤ cos (width m) then Relaxation.omitted (unfolded b) m x else 1
def deficit (b : Angular) (m : ℕ) := ∫ σ, missed b m (dot pole σ) ∂surface

theorem width_limit : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem width_pos (m : ℕ) : 0 < width m := by unfold width; positivity

theorem width_range (m : ℕ) : width m ∈ Ioc (0:ℝ) (π/2) := by
  have hu : width m ≤ 1 := div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg m))
  exact ⟨width_pos m,by linarith [Real.two_le_pi]⟩

theorem missed_range (b : Angular) (m : ℕ) (x : ℝ) : missed b m x ∈ Icc 0 1 := by
  unfold missed
  split
  · exact Relaxation.omitted_range _ _ _
  exact ⟨zero_le_one,le_rfl⟩

theorem missed_int (b : Angular) (m : ℕ) (e : Direction) :
    Integrable (fun σ => missed b m (dot e σ)) surface := by
  have hm : Measurable (missed b m) := Measurable.ite
    (measurableSet_le measurable_id.abs measurable_const) (Relaxation.omitted_measurable _ _)
    measurable_const
  refine (integrable_const (1:ℝ)).mono' ((hm.comp
    (show Measurable (dot e) by unfold dot; fun_prop)).aestronglyMeasurable) ?_
  filter_upwards with σ
  rw [Real.norm_of_nonneg (missed_range _ _ _).1]
  exact (missed_range _ _ _).2

theorem dot_inside : ∀ᵐ σ ∂surface, |dot pole σ| < 1 := by
  have ha : ∀ᵐ σ ∂surface, dot pole σ < 1 := by
    filter_upwards [angle_null (measurableSet_singleton 0) (measure_singleton (0:ℝ))] with σ hσ
    exact (dot_le pole σ).lt_of_ne (fun h => hσ (by simp [h]))
  filter_upwards [ha,antipodal.quasiMeasurePreserving.ae ha] with σ h₁ h₂
  change dot pole (-σ) < 1 at h₂
  rw [dot_flip] at h₂
  exact abs_lt.mpr ⟨by linarith,h₁⟩

theorem deficit_limit (hb : PowerAngles b β ν₀ (π/2) l D) :
    Tendsto (deficit b) atTop (𝓝 0) := by
  have ht : ∀ᵐ σ ∂surface, Tendsto (fun m => missed b m (dot pole σ)) atTop (𝓝 0) := by
    have hc : Tendsto (fun m => cos (width m)) atTop (𝓝 1) := by
      simpa only [Function.comp_def,Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp width_limit
    have hp : ∀ᵐ σ ∂surface, 0 < unfolded b (dot pole σ) := symmetric_positive hb pole
    filter_upwards [dot_inside,hp] with σ hσ h
    apply tendsto_const_nhds.congr'
    filter_upwards [hc.eventually (le_mem_nhds hσ),tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1 / unfolded b (dot pole σ)))] with m hm hm'
    rw [missed,if_pos hm,Relaxation.omitted,min_eq_left ((div_le_iff₀ h).mp hm'),sub_self]
  rw [← integral_zero Direction ℝ (μ := surface)]
  refine tendsto_integral_of_dominated_convergence _
    (fun m => (missed_int b m pole).aestronglyMeasurable) (integrable_const 1) ?_ ht
  intro m
  filter_upwards with σ
  rw [Real.norm_of_nonneg (missed_range _ _ _).1]
  exact (missed_range _ _ _).2

end Late
end FengWangKac.Boltzmann
