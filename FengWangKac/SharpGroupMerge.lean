import FengWangKac.SharpGroupLayout
import FengWangKac.SharpGroupPair
import FengWangKac.SharpGroupIntegral

/-!
# Rectangular pair costs on the original particle space
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {m n r : ℕ} {B C : ℝ}

variable [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N k : ℕ} {U : α × α → E} {W : α → ℝ} {R : (Fin N → α) → ℝ}

def centeredRows (μ : Measure α) (U : α × α → E) (V : Fin N → α) (i j : Fin N) :=
  U (V i,V j) - ∫ x, U (x,V j) ∂μ

theorem normalized_measurable (hu : StronglyMeasurable U) (N : ℕ) :
    Measurable (fun V : Fin N → α => normalized (centeredRows μ U V)) := by
  have hm (i j : Fin N) : StronglyMeasurable (fun V : Fin N → α => centeredRows μ U V i j) :=
    (hu.comp_measurable ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).sub
      (hu.integral_prod_left'.comp_measurable (measurable_pi_apply j))
  refine Measurable.div ?_ measurable_const
  refine Finset.measurable_fun_sum (f := fun j (V : Fin N → α) =>
    ‖∑ i ∈ univ.erase j, centeredRows μ U V i j‖^2) _ ?_
  exact fun j _ => (Finset.stronglyMeasurable_fun_sum (univ.erase j)
    (f := fun i V => centeredRows μ U V i j) fun i _ => hm i j).norm.measurable.pow_const 2

def rectangular (μ : Measure α) (U : α × α → E)
    (e : Layout N n k) (V : Fin N → α) :=
  block μ U (V ∘ Layout.first e) (V ∘ Layout.second e)

def groupWeight (R : (Fin N → α) → ℝ) (a : ℝ) (L : (Fin k → α) → ℝ)
    (e : Layout N n k) (V : Fin N → α) := R V ^ a * L (V ∘ Layout.last e) ^ 2

omit [IsProbabilityMeasure μ] in
theorem groupRows_eq (μ : Measure α) (U : α × α → E)
    (e : Layout N n k) (V : Fin N → α) (σ : Relabel N) :
    groupRows (Layout.first e) (Layout.second e) (centeredRows μ U V) σ =
      rectangular μ U (e.trans σ) V := rfl

theorem Budget.first_labels (h : Budget (law μ N) R (fun i V => W (V i)) C)
    (e : Layout N n k) :
    Budget (groupLaw μ n n (law μ k)) (fun z => R (Layout.merge e z)) (label W) C := by
  have hp := h.pull (Layout.merge_law e μ) (Layout.first e)
  simp only [Layout.merge_first] at hp
  exact hp

omit [IsProbabilityMeasure μ] in
theorem rectangular_merge (μ : Measure α) (U : α × α → E)
    (e : Layout N n k) (z : Triple α n k) :
    rectangular μ U e (Layout.merge e z) = block μ U z.1 z.2.1 := by
  have h₁ : Layout.merge e z ∘ Layout.first e = z.1 := funext (Layout.merge_first e z)
  have h₂ : Layout.merge e z ∘ Layout.second e = z.2.1 := funext (Layout.merge_second e z)
  rw [rectangular,h₁,h₂]

omit [IsProbabilityMeasure μ] in
theorem rectangular_reverse (μ : Measure α) (U : α × α → E)
    (e : Layout N n k) (z : Triple α n k) :
    rectangular μ U e (Layout.merge (Layout.reverse e) z) = block μ U z.2.1 z.1 := by
  have h₁ : Layout.merge (Layout.reverse e) z ∘ Layout.first e = z.2.1 :=
    funext (Layout.merge_second (Layout.reverse e) z)
  have h₂ : Layout.merge (Layout.reverse e) z ∘ Layout.second e = z.1 :=
    funext (Layout.merge_first (Layout.reverse e) z)
  rw [rectangular,h₁,h₂]

theorem groupWeight_merge (R : (Fin N → α) → ℝ) (a : ℝ) (L : (Fin k → α) → ℝ)
    (e : Layout N n k) (z : Triple α n k) :
    groupWeight R a L e (Layout.merge e z) = R (Layout.merge e z) ^ a * L z.2.2 ^ 2 := by
  have h : Layout.merge e z ∘ Layout.last e = z.2.2 := funext (Layout.merge_last e z)
  rw [groupWeight,h]

end FengWangKac.Sharp.Ghost
