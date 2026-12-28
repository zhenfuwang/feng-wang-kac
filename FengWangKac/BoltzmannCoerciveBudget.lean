import FengWangKac.BoltzmannCoerciveSigned
import FengWangKac.BoltzmannExpected

/-! # Integrating a contrast under a product Gaussian weight -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}

def entropy (f g : Velocity → ℝ) := ∫ v, density f g v

def production (f : Velocity → ℝ) := ∫ e, cost f e ∂events

def volumeFactor (a : ℝ) := ∫ v : Velocity, exp (-a*‖v‖^2)

theorem volumeFactor_nonneg (a : ℝ) : 0 ≤ volumeFactor a :=
  integral_nonneg fun _ => (exp_pos _).le

theorem pairBell_factor (a : ℝ) (p : Pair) :
    pairBell a p = exp (-a*‖p.1‖^2) * exp (-a*‖p.2‖^2) := by
  rw [pairBell,energy,mul_add,exp_add]

theorem single_weight (ha : 0 < a) (hd : ∀ v, 0 ≤ h v) (hi : Integrable h) :
    Expected volume (fun p : Pair => pairBell a p * h p.1) (volumeFactor a * ∫ v, h v) := by
  let P := fun v => exp (-a*‖v‖^2) * h v
  have hP : ∀ v, 0 ≤ P v := fun v => mul_nonneg (exp_pos _).le (hd _)
  have hle (v) : P v ≤ h v := mul_le_of_le_one_left (hd _)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _)))
  have hp : Integrable P := by
    refine hi.mono' ((show Measurable (fun v : Velocity => exp (-a*‖v‖^2)) by
      fun_prop).aestronglyMeasurable.mul hi.aestronglyMeasurable) (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (hP v)]
    exact hle v
  have hh : (fun p : Pair => pairBell a p * h p.1) =
      fun p => P p.1 * exp (-a*‖p.2‖^2) := by
    funext p
    rw [pairBell_factor]
    unfold P
    ring
  rw [hh]
  refine ⟨hp.mul_prod (gaussian_integrable_velocity ha),?_⟩
  refine (integral_prod_mul (μ := volume) (ν := volume) P
    (fun v : Velocity => exp (-a*‖v‖^2))).trans_le ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (integral_mono hp hi hle) (volumeFactor_nonneg a)

theorem pair_weight (ha : 0 < a) (hd : ∀ v, 0 ≤ density f g v)
    (hi : Integrable (density f g)) :
    Expected volume (fun p => pairBell a p * pairContrast f g p)
      (2*volumeFactor a*entropy f g) := by
  have h₁ := single_weight ha hd hi
  have h₂ : Expected volume (fun p : Pair => pairBell a p * density f g p.2)
      (volumeFactor a * entropy f g) := by
    have hs := Measure.measurePreserving_swap (μ := (volume : Measure Velocity)) (ν := (volume : Measure Velocity))
    have he : (fun p : Pair => pairBell a p * density f g p.2) =
        (fun p => pairBell a p * density f g p.1) ∘ Prod.swap := by
      funext p
      simp only [Function.comp_apply,pairBell,energy,Prod.fst_swap,Prod.snd_swap,add_comm]
    rw [he]
    exact ⟨hs.integrable_comp_of_integrable h₁.integrable,
      (integral_prod_swap (μ := volume) (ν := volume) (fun p : Pair => pairBell a p * density f g p.1)).trans_le h₁.le⟩
  simp only [pairContrast,mul_add]
  exact (h₁.add h₂).trans (by unfold entropy; linarith)

end HardRelaxation

end FengWangKac.Boltzmann
