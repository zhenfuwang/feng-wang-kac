import FengWangKac.HigherGaussian

/-!
# Normalized Hessian square for the score operator

Conjugating the order-two inequality by the density gives the scalar
inequality used in the weighted maximum principle. The dissipation is
now written directly in terms of the gradients of normalized entries.
-/

noncomputable section
open Real Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac
open Bernstein Higher

def hessianRatio (f : Velocity → ℝ) (v : Velocity) := hessianSquare f v / f v ^ 2

def hessianEntry (f : Velocity → ℝ) (k : Fin 3 × Fin 3) (v : Velocity) :=
  secondPartial f k.1 k.2 v / f v

def hessianEnergy (S : DiffusionFrame) (f : Velocity → ℝ) (v : Velocity) :=
  ∑ k, frameQuadratic S (gradient (hessianEntry f k) v)

namespace Higher
variable {u : ℝ → Velocity → ℝ} {t : ℝ} {f : Velocity → ℝ}

theorem ratio_eq (f : Velocity → ℝ) :
    hessianRatio f = fun x => ∑ k, hessianEntry f k x ^ 2 := by
  simp only [funext_iff, hessianRatio, hessianSquare, hessianEntry, Fintype.sum_prod_type,
    div_pow, Finset.sum_div, implies_true]

theorem entry_smooth (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) (k : Fin 3 × Fin 3) :
    ContDiff ℝ ∞ (hessianEntry f k) :=
  (smooth_D (smooth_D hf (basis k.2)) (basis k.1)).div hf fun x => (hp x).ne'

theorem square_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (hessianSquare f) :=
  ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (smooth_D (smooth_D hf (basis j)) (basis i)).pow 2

theorem ratio_smooth (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) :
    ContDiff ℝ ∞ (hessianRatio f) :=
  (square_smooth hf).div (hf.pow 2) fun x => pow_ne_zero _ (hp x).ne'

theorem square_time (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (ht : 0 < t) (v : Velocity) :
    DifferentiableAt ℝ (fun s => hessianSquare (u s) v) t := by
  unfold hessianSquare
  exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    (ordered_time_diff hu ht [basis i,basis j] v).pow 2

theorem dissipation_eq (S : DiffusionFrame) (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (v : Velocity) :
    secondDissipation S f v = f v ^ 2 * hessianEnergy S f v := by
  have he (i j) : Differentiable ℝ (secondPartial f i j) :=
    (smooth_D (smooth_D hf (basis j)) (basis i)).differentiable (by simp)
  simp only [secondDissipation, hessianEnergy, Fintype.sum_prod_type,
    frameQuadratic, higherTheta_eq (hf.differentiable (by simp)) (he _ _) hp,
    real_inner_smul_left, mul_pow, Finset.mul_sum]
  rfl

theorem ratio_inequality {σ : ℝ → Velocity → DiffusionFrame}
    (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (ht : 0 < t) (hp : ∀ x, 0 < u t x) {C : ℝ} {v : Velocity}
    (hh : higherOperator (σ t v) (8 * π * u t v)
        (fun s x => hessianSquare (u s) x / u s x) t v ≤
        -(secondDissipation (σ t v) (u t) v / u t v) +
        C * (hessianSquare (u t) v / u t v / bracket v + bracket v ^ 3 * u t v)) :
    scoreOperator (σ t v) (logGradient (u t) v) (fun s => hessianRatio (u s)) t v ≤
      -hessianEnergy (σ t v) (u t) v +
      C * (hessianRatio (u t) v / bracket v + bracket v ^ 3) := by
  have hf : ContDiff ℝ ∞ (u t) := smooth_space hu ht
  have hs : ContDiff ℝ (1 + 1) (fun x => hessianSquare (u t) x / u t x) :=
    ((square_smooth hf).div hf fun x => (hp x).ne').of_le
      (WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top))
  have hd := (square_time hu ht v).div (h.time t ht v) (hp v).ne'
  have he : (fun s x => hessianSquare (u s) x / u s x / u s x) = fun s => hessianRatio (u s) :=
    funext fun s => funext fun x => by rw [hessianRatio, div_div, sq]
  rw [h.higher_conjugate (g := fun s x => hessianSquare (u s) x / u s x) ht hp hs hd,
    he, dissipation_eq _ hf hp] at hh
  apply le_of_mul_le_mul_left _ (hp v)
  apply hh.trans_eq
  have hv := bracket_pos v
  have hx := hp v
  rw [hessianRatio]
  field_simp

end Higher
end FengWangKac
