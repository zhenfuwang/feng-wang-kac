import FengWangKac.LandauStageCommutator

/-! # Hessian production and dissipation before the stopping time -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

namespace Flow
open Finset
variable {G : ℝ}

/-- Exact summed identity in Lemma 2.8 for m = 2. -/
theorem hessian_identity (h : Flow S u σ)
    (ht : 0 < t) (hts : t ≤ S)
    (hp : ∀ x, 0 < u t x)
    (ha : Higher.regular (entries (σ t))) (ha' : ∀ q, Higher.regular (partialEntries q (entries (σ t))))
    (v : Velocity) :
    higherOperator (σ t v) (8 * π * u t v)
      (fun s x => hessianSquare (u s) x / u s x) t v =
      -2 / u t v * secondDissipation (σ t v) (u t) v +
      2 / u t v * secondRemainder (σ t) (u t) v := by
  let g := fun (i j : Fin 3) s x => secondPartial (u s) i j x ^ 2 / u s x
  have hf : ContDiff ℝ ∞ (u t) := smooth_space h.smooth ht
  have hs (i j) : ContDiff ℝ ∞ (g i j t) :=
    ((smooth_D (smooth_D hf (basis j)) (basis i)).pow 2).div hf fun x => (hp x).ne'
  have hd (i j) : DifferentiableAt ℝ (fun s => g i j s v) t :=
    ((ordered_time_diff h.smooth ht [basis i, basis j] v).pow 2).div (h.time t ht v) (hp v).ne'
  have he : (fun s x => hessianSquare (u s) x / u s x) = fun s x => ∑ i, ∑ j, g i j s x := by
    simp only [hessianSquare, sum_div, g]
  rw [he, higherOperator_sum (g := fun i s x => ∑ j, g i j s x)
    (fun i => ContDiff.sum fun j _ => hs i j)
    (fun i => DifferentiableAt.fun_sum fun j _ => hd i j)]
  unfold secondDissipation secondRemainder
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [higherOperator_sum (hs i) (hd i)]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc (2 / u t v)]
  exact h.second_quotient ht hts hp ha ha' (basis i) (basis j) v

/-- Differential inequality of Lemma 2.8, with a constant independent of
the point and of all second and higher derivatives of the solution. -/
theorem hessian_inequality (h : Flow S u σ)
    (ht : 0 < t) (hts : t ≤ S)
    (hb : HigherBounds A B G c (u t) (σ t)) (v : Velocity) :
    higherOperator (σ t v) (8 * π * u t v)
      (fun s x => hessianSquare (u s) x / u s x) t v ≤
      -(secondDissipation (σ t v) (u t) v / u t v) +
      Higher.cost (Higher.factor A B G) c *
        (hessianSquare (u t) v / u t v / bracket v + bracket v ^ 3 * u t v) := by
  rw [h.hessian_identity ht hts hb.pos hb.diff hb.diff']
  have hp := hb.pos v
  have hv := bracket_pos v
  have hr := hb.remainder (smooth_space h.smooth ht) v
  field_simp at hr ⊢
  linarith only [hr]

theorem ratio_inequality {σ : ℝ → Velocity → DiffusionFrame}
    (h : Flow S u σ)
    (ht : 0 < t) (hts : t ≤ S) (hp : ∀ x, 0 < u t x) {C : ℝ} {v : Velocity}
    (hh : higherOperator (σ t v) (8 * π * u t v)
        (fun s x => hessianSquare (u s) x / u s x) t v ≤
        -(secondDissipation (σ t v) (u t) v / u t v) +
        C * (hessianSquare (u t) v / u t v / bracket v + bracket v ^ 3 * u t v)) :
    scoreOperator (σ t v) (logGradient (u t) v) (fun s => hessianRatio (u s)) t v ≤
      -hessianEnergy (σ t v) (u t) v +
      C * (hessianRatio (u t) v / bracket v + bracket v ^ 3) := by
  have hf : ContDiff ℝ ∞ (u t) := smooth_space h.smooth ht
  have hs : ContDiff ℝ (1 + 1) (fun x => hessianSquare (u t) x / u t x) :=
    ((square_smooth hf).div hf fun x => (hp x).ne').of_le
      (WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top))
  have hd := (square_time h.smooth ht v).div (h.time t ht v) (hp v).ne'
  have he : (fun s x => hessianSquare (u s) x / u s x / u s x) = fun s => hessianRatio (u s) :=
    funext fun s => funext fun x => by rw [hessianRatio, div_div, sq]
  rw [h.higher_conjugate (g := fun s x => hessianSquare (u s) x / u s x) ht hts hp hs hd,
    he, dissipation_eq _ hf hp] at hh
  apply le_of_mul_le_mul_left _ (hp v)
  apply hh.trans_eq
  have hv := bracket_pos v
  have hx := hp v
  rw [hessianRatio]
  field_simp

end Flow

end Stage

end Landau

end FengWangKac
