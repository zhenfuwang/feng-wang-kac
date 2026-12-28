import FengWangKac.LandauWalkExpansion
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Exact identity plus a smooth matrix times the signed step -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}

theorem scalar_pullback (hW : ContDiff ℝ ∞ W) (hI : I.length ≤ n) :
    ∃ H : Profile → Params → ℝ, Expansion W n H ∧
      ∀ (g : Profile) (r : ℝ) (w x : Velocity),
        partialD I (g.val ∘ shift W r w) x =
          partialD I g.val (jump W (r,w,x)) + r * H g (r,w,x) := by
  induction I generalizing n with
  | nil =>
    refine ⟨_,(Expansion.atom (W := W) [] hI).mul (contDiff_const (c := (0:ℝ))),?_⟩
    intro g r w x
    simp [shift]
  | cons i I ih =>
    cases n with
    | zero => simp at hI
    | succ n =>
      have hi := Nat.le_of_succ_le_succ hI
      obtain ⟨H,hH,h⟩ := ih hi
      refine ⟨_,(cross_expansion hW hi i).add (hH.derivative hW i),?_⟩
      intro g r w x
      have hs := (atSpace_smooth (hH.regular hW g) r w).differentiable (by simp)
      have hf := ((smooth g.property I).comp (shift_smooth hW r w)).differentiable (by simp)
      have he : partialD I (g.val ∘ shift W r w) =
          fun y => (partialD I g.val ∘ shift W r w) y + r * atSpace (H g) r w y :=
        funext (h g r w)
      rw [cons,he,D_add hf ((differentiable_const r).fun_mul hs),
        D_mul (differentiable_const r) hs]
      have hc : D (basis i) (partialD I g.val ∘ shift W r w) x =
          partialD (i::I) g.val (jump W (r,w,x)) + r * crossTerms W i I g (r,w,x) :=
        chain hW (smooth g.property I) i (r,w,x)
      rw [hc,show D (basis i) (fun _ : Velocity => r) x = 0 by simp [D]]
      simp only [dx,zero_mul,zero_add]
      ring

theorem pullback (hW : ContDiff ℝ ∞ W) (n : ℕ) :
    ∃ A : Params → Jet n →L[ℝ] Jet n, ContDiff ℝ ∞ A ∧
      ∀ f : Velocity → ℝ, ContDiff ℝ ∞ f → ∀ r w x,
        bundle n (f ∘ shift W r w) x =
          bundle n f (jump W (r,w,x)) + r • A (r,w,x) (bundle n f (jump W (r,w,x))) := by
  have h (I : Index n) :
      ∃ B : Params → Jet n →L[ℝ] ℝ, ContDiff ℝ ∞ B ∧
        ∀ f : Velocity → ℝ, ContDiff ℝ ∞ f → ∀ r w x,
        partialD I.val (f ∘ shift W r w) x = partialD I.val f (jump W (r,w,x)) +
          r * B (r,w,x) (bundle n f (jump W (r,w,x))) := by
    obtain ⟨H,hH,he⟩ := scalar_pullback hW I.property
    obtain ⟨B,hB,hb⟩ := hH.row
    refine ⟨B,hB,fun f hf r w x => ?_⟩
    exact (he ⟨f,hf⟩ r w x).trans (by rw [hb])
  choose B hB he using h
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Index n => ℝ)).symm
  let A (θ : Params) := e.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => B i θ))
  refine ⟨A,contDiff_clm_apply_iff.mpr ?_,?_⟩
  · intro z
    exact (contDiff_piLp 2).mpr fun i => (hB i).clm_apply contDiff_const
  intro f hf r w x
  ext I
  exact he I f hf r w x

end Walk

end Landau

end FengWangKac
