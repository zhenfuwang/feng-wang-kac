import FengWangKac.BoltzmannRadialCross

/-! # Separated values force either a steep step or a radial defect -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace Radial

open Approximation
variable {seq : ℕ → Velocity → ℝ}
variable {κ θ₁ ℓ α₀ α₁ ζ ζ₀ : ℝ} {σ₁ : ℕ → ℕ}
variable {p₁' p₂' z z' Y M N a₀ b₀ c₀ P₁ P₂ H₁ H₂ u₁ u₂ w₁ w₂ σ₀ ρ₁ δ₁ δ₂ B₁ B₂ A₀ : ℝ}

def excess (ε a d : ℝ) := max (a-d-4*ε*a) 0

def step (n i : ℕ) (F P : ℕ → ℝ) :=
  (√(F i)-√(F (i+1)))^2 + (tax (F 0) (F n) (P 0) (P n) +
    tax (F 0) (F (i+1)) (P 0) (P (i+1)) + tax (F (i+1)) (F n) (P (i+1)) (P n))

def weight (ε : ℝ) := 2/(toll ε)^2

theorem weight_pos (he : 0 < ε) : 0 < weight ε := div_pos two_pos (pow_pos (toll_pos he) 2)

theorem step_nn {F : ℕ → ℝ} (h : ∀ i, 0 < F i) (P : ℕ → ℝ) (n i : ℕ) :
    0 ≤ step n i F P :=
  add_nonneg (sq_nonneg _) (add_nonneg (add_nonneg (tax_nn (h _) (h _) _ _)
    (tax_nn (h _) (h _) _ _)) (tax_nn (h _) (h _) _ _))

theorem chain {F : ℕ → ℝ} (h : ∀ i, 0 < F i) (P : ℕ → ℝ) (he : 0 < ε)
    (hu : ε ≤ 1/4) (n : ℕ) :
    excess ε (F 0) (F n) ≤ weight ε * ∑ i ∈ Finset.range n, step n i F P := by
  have hp := weight_pos he
  have hq := Finset.sum_nonneg (s := Finset.range n) (fun i _ => step_nn h P n i)
  have hv := mul_nonneg hp.le hq
  refine max_le ?_ hv
  by_cases hx : F 0 - F n - 4*ε*F 0 ≤ 0
  · exact hx.trans hv
  have ha := h 0
  have hd := h n
  obtain ⟨i,hi,h₁,h₂⟩ := cross_step (F := F) (a := F 0-ε*F 0) (n := n)
    (by nlinarith) (by nlinarith)
  have ht : F 0/2*(toll ε)^2 ≤ step n i F P := by
    unfold step
    by_cases hw : F (i+1) ≤ F 0 - 2*ε*F 0
    · exact le_add_of_le_of_nonneg (large_jump ha (h _) he hu h₁ hw)
        (add_nonneg (add_nonneg (tax_nn (h _) (h _) _ _) (tax_nn (h _) (h _) _ _))
          (tax_nn (h _) (h _) _ _))
    exact le_add_of_nonneg_of_le (sq_nonneg _)
      (cycle he hu ha hd (h _) (by nlinarith) (by linarith) (by nlinarith) _ _ _)
  refine le_trans (b := F 0) (by nlinarith) ?_
  have hw := toll_pos he
  refine le_trans (b := weight ε * (F 0/2*(toll ε)^2)) ?_
    (mul_le_mul_of_nonneg_left (ht.trans
      (Finset.single_le_sum (f := fun j => step n j F P) (fun j _ => step_nn h P n j)
        (Finset.mem_range.mpr hi))) hp.le)
  unfold weight
  exact le_of_eq (by field_simp)

end Radial
end Fisher
end FengWangKac.Boltzmann
