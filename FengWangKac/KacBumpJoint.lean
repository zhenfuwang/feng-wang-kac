import FengWangKac.KacBump

/-!
# Joint regularity of the kernel of the mollified generator

The differentiation in the generator acts on the source coordinate W.
The observation coordinate V is a smooth parameter. This gives uniform
bounds on compact sets of pairs (V,W) with W away from collisions.
-/

noncomputable section
open MeasureTheory InnerProductSpace
open scoped ContDiff Topology

namespace FengWangKac
namespace KacBump

variable {N : ℕ} {z : Configuration N × Configuration N}

private theorem gradient_joint {f : Configuration N → Configuration N → ℝ}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) z) (i : Fin N) :
    ContDiffAt ℝ ∞ (fun p : Configuration N × Configuration N =>
      particleGradient (f p.1) i p.2) z := by
  let u := fun x : (Configuration N × Configuration N) × Velocity =>
    (x.1.1, Function.update x.1.2 i x.2)
  have hu : ContDiff ℝ ∞ u := by
    refine (contDiff_fst.comp contDiff_fst).prodMk (contDiff_pi.mpr ?_)
    intro j
    by_cases he : j = i
    · subst j
      simp only [Function.update_self]
      exact contDiff_snd
    · simp only [Function.update_of_ne he]
      exact (contDiff_apply ℝ Velocity j).comp (contDiff_snd.comp contDiff_fst)
  let g := fun x : Configuration N × Configuration N => x.2 i
  let F := fun (x : Configuration N × Configuration N) (v : Velocity) =>
    f x.1 (Function.update x.2 i v)
  have hg : ContDiffAt ℝ ∞ g z := ((contDiff_apply ℝ Velocity i).comp contDiff_snd).contDiffAt
  have h : ContDiffAt ℝ ∞ (Function.uncurry F) (z,g z) := by
    change ContDiffAt ℝ ∞ (Function.uncurry f ∘ u) _
    exact (show ContDiffAt ℝ ∞ (Function.uncurry f) (u (z,g z)) by
      simpa [g,u] using hf).comp _ hu.contDiffAt
  exact (toDual ℝ Velocity).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp
    z (ContDiffAt.fderiv (f := F) h hg (by simp))

private theorem divergence_joint {f : Configuration N → Configuration N → Velocity}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) z) (i : Fin N) :
    ContDiffAt ℝ ∞ (fun p : Configuration N × Configuration N =>
      particleDivergence (f p.1) i p.2) z := by
  refine ContDiffAt.sum fun k _ => ?_
  let q := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k
  have hc := q.contDiff.contDiffAt.comp z hf
  exact q.contDiff.contDiffAt.comp z
    (gradient_joint (f := fun V W => f V W k) hc i)

private theorem flux_joint (n : ℕ) {i j : Fin N} (hz : z.2 i ≠ z.2 j) :
    ContDiffAt ℝ ∞ (fun p : Configuration N × Configuration N =>
      kacPairFlux (particleBumpTest n p.1) i j p.2) z := by
  have hb : ContDiffAt ℝ ∞ (Function.uncurry (particleBumpTest (N := N) n)) z :=
    ((particleBump_smooth n).comp (contDiff_fst.sub contDiff_snd)).contDiffAt
  have hp : ContDiffAt ℝ ∞ (fun p : Configuration N × Configuration N =>
      p.2 i - p.2 j) z :=
    (((contDiff_apply ℝ Velocity i).sub (contDiff_apply ℝ Velocity j)).comp
      contDiff_snd).contDiffAt
  have hg := (gradient_joint hb i).sub (gradient_joint hb j)
  have hn := hp.norm ℝ (sub_ne_zero.mpr hz)
  have hn₀ := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
  exact (hn.inv hn₀).smul
    (hg.sub (((hp.inner ℝ hg).div (hn.pow 2) (pow_ne_zero 2 hn₀)).smul hp))

theorem generator_joint (n : ℕ) (hz : Function.Injective z.2) :
    ContDiffAt ℝ ∞ (fun p : Configuration N × Configuration N =>
      kacGenerator (particleBumpTest n p.1) p.2) z := by
  apply ContDiffAt.div_const
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j hj => ?_
  have h := flux_joint n (hz.ne (Finset.mem_Ioi.mp hj).ne)
  let f := fun V : Configuration N => kacPairFlux (particleBumpTest n V) i j
  exact (divergence_joint (f := f) h i).sub (divergence_joint (f := f) h j)

end KacBump
end FengWangKac
