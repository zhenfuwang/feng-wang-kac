import FengWangKac.BoltzmannMixedTrilinear

/-! # Translation differentiates all three factors and fixes the collision parameters -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}
variable {ρ : Measure ℝ} {δ : ℝ}

def shiftedTriple (P A B : Velocity → ℝ) (u y z v : Velocity) :=
  P (v+u) * A (v+y) * B (v+z)

theorem shiftedTriple_diff (hP : Differentiable ℝ P) (hA : Differentiable ℝ A)
    (hB : Differentiable ℝ B) (u y z : Velocity) : Differentiable ℝ (shiftedTriple P A B u y z) :=
  ((hP.comp (differentiable_id.add_const _)).mul
    (hA.comp (differentiable_id.add_const _))).mul (hB.comp (differentiable_id.add_const _))

theorem direction_shift (hf : Differentiable ℝ f) (p y v : Velocity) :
    D p (fun z => f (z+y)) v = D p f (v+y) := by
  have hd := (hf (v+y)).hasFDerivAt.comp v ((hasFDerivAt_id (𝕜 := ℝ) v).add_const y)
  exact congrArg (fun T : Velocity →L[ℝ] ℝ => T p) hd.fderiv

theorem direction_triple (hP : Differentiable ℝ P) (hA : Differentiable ℝ A)
    (hB : Differentiable ℝ B) (p u y z v : Velocity) :
    D p (shiftedTriple P A B u y z) v =
      shiftedTriple (D p P) A B u y z v + shiftedTriple P (D p A) B u y z v +
        shiftedTriple P A (D p B) u y z v := by
  have hp : Differentiable ℝ (fun v => P (v+u)) := hP.comp (differentiable_id.add_const _)
  have ha : Differentiable ℝ (fun v => A (v+y)) := hA.comp (differentiable_id.add_const _)
  have hb : Differentiable ℝ (fun v => B (v+z)) := hB.comp (differentiable_id.add_const _)
  unfold shiftedTriple
  rw [D_mul (show Differentiable ℝ (fun v => P (v+u) * A (v+y)) from hp.mul ha) hb,D_mul hp ha,direction_shift hP,direction_shift hA,direction_shift hB]
  ring

def sampleFlux (P A B : Velocity → ℝ) (z : Spin × ℝ) (v : Velocity) :=
  spinFlux P A B v z.2 z.1

theorem sampleFlux_eq (P A B : Velocity → ℝ) (x : Spin) (s : ℝ) :
    sampleFlux P A B (x,s) = fun v =>
      shiftedTriple P A B (-(spoke x 0)) (kick s x) (-(spoke x 0)-kick s x) v -
      shiftedTriple P A B (-(spoke x 0)) 0 (-(spoke x 0)) v := by
  funext v
  simp only [sampleFlux,spinFlux,spinGain,spinLoss,partner,shiftedTriple,add_zero,
    sub_eq_add_neg,add_assoc]

theorem sampleFlux_diff (hP : Differentiable ℝ P) (hA : Differentiable ℝ A)
    (hB : Differentiable ℝ B) (z : Spin × ℝ) : Differentiable ℝ (sampleFlux P A B z) := by
  rw [show z = (z.1,z.2) from rfl,sampleFlux_eq]
  exact (shiftedTriple_diff hP hA hB _ _ _).sub (shiftedTriple_diff hP hA hB _ _ _)

theorem direction_sampleFlux (hP : Differentiable ℝ P) (hA : Differentiable ℝ A)
    (hB : Differentiable ℝ B) (p : Velocity) (z : Spin × ℝ) (v : Velocity) :
    D p (sampleFlux P A B z) v = sampleFlux (D p P) A B z v +
      sampleFlux P (D p A) B z v + sampleFlux P A (D p B) z v := by
  have he {f g : Velocity → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
      D p (fun v => f v - g v) v = D p f v - D p g v := by
    simp only [D,fderiv_fun_sub (hf v) (hg v),ContinuousLinearMap.sub_apply]
  obtain ⟨x,s⟩ := z
  simp only [sampleFlux_eq,he (shiftedTriple_diff hP hA hB _ _ _)
    (shiftedTriple_diff hP hA hB _ _ _),direction_triple hP hA hB]
  ring

end FengWangKac.Boltzmann
