import FengWangKac.BoltzmannAppendixComparison

/-! # Reading the angular and speed restrictions in collision frames -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

open Decay

def mask (ε s r : ℝ) : ℝ := if cos s ≤ cos ε ∧ ε ≤ |r| then 1 else 0

theorem mask_range (ε s r : ℝ) : mask ε s r ∈ Icc (0:ℝ) 1 := by
  unfold mask
  split <;> simp

theorem mask_measurable (ε s : ℝ) : Measurable (fun x : Spin => mask ε s x.1) := by
  unfold mask
  by_cases h : cos s ≤ cos ε
  · simp only [h,true_and]
    exact Measurable.ite (measurableSet_le measurable_const measurable_fst.abs)
      measurable_const measurable_const
  simp only [h,false_and,if_false]
  exact measurable_const

theorem mask_scaled (ε s r : ℝ) : mask ε s (cos (s/2)*r) ≤ mask ε s r := by
  have he : |cos (s/2)*r| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  unfold mask
  split
  · rename_i h
    rw [if_pos ⟨h.1,h.2.trans he⟩]
  split <;> norm_num

def retained (ε : ℝ) (v : Velocity) (p : Impact) : ℝ :=
  if cosine (v,p.1) p.2 ≤ cos ε ∧ ε ≤ speed (v,p.1) then 1 else 0

theorem retained_measurable (ε : ℝ) (v : Velocity) : Measurable (retained ε v) := by
  have hm := measurable_cosine.comp (fixFirst_meas v)
  have hp : Measurable (fun p : Impact => speed (v,p.1)) :=
    (measurable_const.sub measurable_fst).norm
  exact Measurable.ite ((measurableSet_le hm measurable_const).inter
    (measurableSet_le measurable_const hp)) measurable_const measurable_const

theorem retained_rate (hγ : VerySoft γ) (b : Angular) (ε : ℝ) (v : Velocity) (p : Impact) :
    partnerRate b γ v p * retained ε v p = cutoff b γ ε ((v,p.1),p.2) := by
  have hg : ¬ 0 ≤ γ := by linarith [hγ.2]
  rw [partnerRate,retained,cutoff_eq]
  simp only [hg,false_or,mul_ite,mul_one,mul_zero]

theorem speed_partner (v : Velocity) (x : Spin) :
    speed (v,partner v x) = |x.1| := by
  change ‖v - (v-spoke x 0)‖ = _
  rw [sub_sub_cancel,spoke_norm]

theorem retained_draw (ε : ℝ) (v : Velocity) (s : ℝ) {x : Spin} (hx : 0 < x.1) :
    retained ε v (draw v s x) = mask ε s x.1 := by
  have hc : cosine (v,(draw v s x).1) (draw v s x).2 = cos s := by
    rw [cosine,draw_partner,incoming_partner v hx]
    exact scatter_cosine s x.2
  rw [retained,hc,draw_partner,speed_partner,mask]

end Appendix

end FengWangKac.Boltzmann
