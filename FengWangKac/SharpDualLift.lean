import FengWangKac.SharpDualSingular
import FengWangKac.LandauBilinear

/-!
# The centered flux as a Hilbert-valued pair kernel
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Ghost Rosenthal

variable {v w z p u : Velocity}

variable {φ : Velocity → Velocity}

def raiseDual (v : Velocity) : Velocity →L[ℝ] AffineMode :=
  Real.sqrt (bracket v) • pullback v

theorem raiseDual_sq (v p : Velocity) : ‖raiseDual v p‖^2 = dualSq v p := by
  rw [raiseDual,ContinuousLinearMap.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt (bracket_pos _).le,pullback_sq,dualSq]

theorem continuous_raiseDual : Continuous (fun z : Velocity × Velocity => raiseDual z.1 z.2) := by
  simp only [raiseDual,ContinuousLinearMap.smul_apply,pullback_apply,bracket]
  fun_prop

theorem measurable_coulomb :
    Measurable (fun z : Velocity × Velocity => coulomb z.1 z.2) := by
  have hz : Continuous (Prod.fst : Velocity × Velocity → Velocity) := continuous_fst
  have hp : Continuous (Prod.snd : Velocity × Velocity → Velocity) := continuous_snd
  exact hz.norm.measurable.inv.smul (hp.measurable.sub
    (((hz.inner (𝕜 := ℝ) hp).measurable.div (hz.norm.measurable.pow_const 2)).smul hz.measurable))

theorem measurable_flux {g : Velocity × Velocity → Velocity} (hg : Measurable g) :
    Measurable (fun z : Velocity × Velocity =>
      raiseDual z.2 (coulomb (z.2-z.1) (g z))) := by
  have hz : Measurable (fun z : Velocity × Velocity => z.2-z.1) :=
    (continuous_snd.sub continuous_fst).measurable
  have hc := measurable_coulomb.comp (hz.prodMk hg)
  have hu := continuous_raiseDual.measurable.comp (measurable_snd.prodMk hc)
  simpa only [Function.comp_def] using hu

def flux (φ : Velocity → Velocity) (z : Velocity × Velocity) :=
  coulomb (z.2-z.1) (φ z.2-φ z.1)

def lifted (φ : Velocity → Velocity) (z : Velocity × Velocity) :=
  raiseDual z.2 (flux φ z)

theorem measurable_lifted (hφ : Measurable φ) : Measurable (lifted φ) :=
  measurable_flux ((hφ.comp measurable_snd).sub (hφ.comp measurable_fst))

theorem lifted_sub (φ : Velocity → Velocity) (x y : Velocity) :
    lifted φ (x,y) =
      raiseDual y (coulomb (y-x) (φ y)) - raiseDual y (coulomb (y-x) (φ x)) := by
  obtain ⟨A,hA⟩ := coulomb_linearMap_apply (y-x)
  change raiseDual y (coulomb (y-x) (φ y-φ x)) = _
  simp only [← hA,map_sub]

theorem lifted_near {M : ℝ} (hm : 0 ≤ M) (φ : Velocity → Velocity)
    (hd : ‖φ v-φ w‖ ≤ ‖v-w‖*M) :
    ‖lifted φ (w,v)‖^2 ≤ (bracket v + bracket w)^3 * M^2 := by
  have hp := bracket_pos v
  have hq := bracket_pos w
  have h : ‖coulomb (v-w) (φ v-φ w)‖ ≤ M := by
    by_cases hz : v = w
    · simpa [hz] using hm
    exact (norm_coulomb_le _ _).trans
      ((div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz))).mpr
        (by simpa [mul_comm] using hd))
  change ‖raiseDual v (coulomb (v-w) (φ v-φ w))‖^2 ≤ _
  rw [raiseDual_sq]
  exact (dualSq_le _ _).trans (mul_le_mul
    (pow_le_pow_left₀ hp.le (le_add_of_nonneg_right hq.le) _)
    (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity) (by positivity))

end FengWangKac.Sharp.DualFlux
