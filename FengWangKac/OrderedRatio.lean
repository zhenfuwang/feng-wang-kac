import FengWangKac.HigherBernsteinBasic

/-!
# Normalized ordered derivative square for the score operator

Conjugating the order-m inequality by the density gives the scalar
inequality used in the weighted maximum principle. The dissipation is
now written directly in terms of the gradients of normalized entries.
-/

noncomputable section
open Real Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac
open Bernstein Higher

namespace Ordered
variable {u : ℝ → Velocity → ℝ} {t : ℝ} {f : Velocity → ℝ} {m : ℕ}

def ratio (m : ℕ) (f : Velocity → ℝ) (v : Velocity) := orderedSquare m f v / f v ^ 2

def entry (f : Velocity → ℝ) (I : Fin m → Fin 3) (v : Velocity) := orderedD I f v / f v

def energy (m : ℕ) (S : DiffusionFrame) (f : Velocity → ℝ) (v : Velocity) :=
  ∑ I : Fin m → Fin 3, frameQuadratic S (gradient (entry f I) v)

theorem ratio_eq (m : ℕ) (f : Velocity → ℝ) :
    ratio m f = fun x => ∑ I : Fin m → Fin 3, entry f I x ^ 2 := by
  simp only [funext_iff,ratio,orderedSquare,entry,div_pow,Finset.sum_div,implies_true]

theorem entry_smooth (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) (I : Fin m → Fin 3) :
    ContDiff ℝ ∞ (entry f I) :=
  (orderedD_smooth hf I).div hf fun x => (hp x).ne'

theorem square_smooth (m : ℕ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (orderedSquare m f) :=
  ContDiff.sum fun I _ => (orderedD_smooth hf I).pow 2

theorem ratio_smooth (m : ℕ) (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) :
    ContDiff ℝ ∞ (ratio m f) :=
  (square_smooth m hf).div (hf.pow 2) fun x => pow_ne_zero _ (hp x).ne'

theorem square_time (m : ℕ) (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (ht : 0 < t) (v : Velocity) :
    DifferentiableAt ℝ (fun s => orderedSquare m (u s) v) t := by
  unfold orderedSquare
  exact DifferentiableAt.fun_sum fun I _ =>
    (ordered_time_diff hu ht ((List.ofFn I).map basis) v).pow 2

theorem dissipation_eq (m : ℕ) (S : DiffusionFrame) (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (v : Velocity) :
    orderedDissipation m S f v = f v ^ 2 * energy m S f v := by
  have he (I : Fin m → Fin 3) : Differentiable ℝ (orderedD I f) :=
    (orderedD_smooth hf I).differentiable (by simp)
  simp only [orderedDissipation,energy,frameQuadratic,
    higherTheta_eq (hf.differentiable (by simp)) (he _) hp,
    real_inner_smul_left,mul_pow,Finset.mul_sum]
  rfl

theorem ratio_inequality {σ : ℝ → Velocity → DiffusionFrame}
    (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (ht : 0 < t) (hp : ∀ x, 0 < u t x) {C : ℝ} {v : Velocity}
    (hh : higherOperator (σ t v) (8 * π * u t v)
        (fun s x => orderedSquare m (u s) x / u s x) t v ≤
        -(orderedDissipation m (σ t v) (u t) v / u t v) +
        C * (orderedSquare m (u t) v / u t v / bracket v + bracket v ^ (2*m-1) * u t v)) :
    scoreOperator (σ t v) (logGradient (u t) v) (fun s => ratio m (u s)) t v ≤
      -energy m (σ t v) (u t) v +
      C * (ratio m (u t) v / bracket v + bracket v ^ (2*m-1)) := by
  have hf : ContDiff ℝ ∞ (u t) := smooth_space hu ht
  have hs : ContDiff ℝ (1 + 1) (fun x => orderedSquare m (u t) x / u t x) :=
    ((square_smooth m hf).div hf fun x => (hp x).ne').of_le
      (WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top))
  have hd := (square_time m hu ht v).div (h.time t ht v) (hp v).ne'
  have he : (fun s x => orderedSquare m (u s) x / u s x / u s x) = fun s => ratio m (u s) :=
    funext fun s => funext fun x => by rw [ratio, div_div, sq]
  rw [h.higher_conjugate (g := fun s x => orderedSquare m (u s) x / u s x) ht hp hs hd,
    he, dissipation_eq m _ hf hp] at hh
  apply le_of_mul_le_mul_left _ (hp v)
  apply hh.trans_eq
  have hv := bracket_pos v
  have hx := hp v
  rw [ratio]
  field_simp

end Ordered
end FengWangKac
