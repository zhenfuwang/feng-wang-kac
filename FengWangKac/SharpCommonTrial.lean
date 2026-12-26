import FengWangKac.SharpCommonTensor
import FengWangKac.SharpCommonMean
import FengWangKac.SharpCommonUniform

/-!
# Uniform product moments of common translation derivatives

The index set includes all particle counts, all allowed radii and
all initial densities. The first derivative uses centering. All higher
orders use convexity for the empirical average.
-/

noncomputable section
open Real MeasureTheory
open scoped ContDiff
namespace FengWangKac.Sharp.Common
open HigherBernstein

structure Trial (l L G H : ℝ) where
  n : ℕ
  count : 1 ≤ n
  d : Datum G H
  profile : GaussianProfile l L d.ref
  budget : (n:ℝ) * d.h^2 ≤ 1

namespace Trial
variable {l L G H : ℝ}

abbrev States (x : Trial l L G H) := Configuration x.n

def density (x : Trial l L G H) : States x → ℝ := tensorDensity x.d.ref

def family (l L G H : ℝ) :=
  Uniform (Y := States) (fun x : Trial l L G H => x.d.h) (fun x => x.density)

def shifted (y : Σ x : Trial l L G H, States x) := vary y.1.density y.2

theorem pos (x : Trial l L G H) (V : States x) : 0 < x.density V :=
  tensorDensity_pos x.d.positive V

theorem smooth (x : Trial l L G H) : ContDiff ℝ ∞ x.density := product_smooth x.d.smooth

theorem calculus (l L G H : ℝ) : Calculus (family l L G H) :=
  uniform_calculus (fun x => x.d.small) (fun x => x.d.large)
    (fun x => x.smooth.continuous.measurable) (fun x V => (x.pos V).le)

theorem log_moment (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (I : Word) (hi : 0 < I.length) :
    family l L G H I.length (logarithmic shifted (fun _ => 0) I) := by
  intro r hr
  have hr' := zero_lt_one.trans hr
  rcases (show 1 ≤ I.length from hi).eq_or_lt with hi|hi
  · obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hi.symm
    let M := exp (scoreCost l L G)
    refine ⟨(⌈r⌉₊.factorial:ℝ) * (M + M),by unfold M; positivity,fun x => ?_⟩
    have hs : ContDiff ℝ ∞ (logDensity x.d.ref) :=
      x.d.smooth.log fun v => (x.d.positive v).ne'
    have he (V : States x) :
        logarithmic shifted (fun _ => 0) [i] ⟨x,V⟩ =
          ∑ j, partialD [i] (logDensity x.d.ref) (V j) :=
      logarithmic_product x.d.smooth x.d.positive _ _
    simp only [he,List.length_singleton,pow_one]
    obtain ⟨hu,hv⟩ := score_sum hl hL x.d x.profile i x.budget hr'
    have hc := (HigherBernstein.smooth hs [i]).continuous
    exact ⟨by fun_prop,hu,hv⟩
  obtain ⟨A,hA,ha⟩ := Datum.log_growth G H I (by omega)
  refine ⟨1 + momentBound l L A r,
    add_pos_of_pos_of_nonneg zero_lt_one (momentBound_nonneg hL _ _ _),fun x => ?_⟩
  let U := fun v => x.d.h ^ (I.length - 2) * partialD I (logDensity x.d.ref) v
  have hs : ContDiff ℝ ∞ (logDensity x.d.ref) :=
    x.d.smooth.log fun v => (x.d.positive v).ne'
  have hm : Continuous U := continuous_const.mul (HigherBernstein.smooth hs I).continuous
  have hb (v) : |U v| ≤ 1 * exp (A * bracket v) := by
    unfold U
    rw [one_mul,abs_mul,abs_of_nonneg (pow_nonneg x.d.small.le _)]
    exact ha _ _
  obtain ⟨hu,hv⟩ := exp_moment hl hL zero_le_one hr' x.profile hm.measurable hb
  rw [Real.one_rpow,one_mul] at hv
  have hU : Moment x.d.ref U r (1 + momentBound l L A r) :=
    ⟨hm.measurable,hu,hv.trans (le_add_of_nonneg_left zero_le_one)⟩
  have he : (fun V : States x =>
      x.d.h ^ I.length * logarithmic shifted (fun _ => 0) I ⟨x,V⟩) =
      fun V => x.d.h^2 * ∑ j, U (V j) := by
    funext V
    have hh : logarithmic shifted (fun _ => 0) I ⟨x,V⟩ =
        ∑ j, partialD I (logDensity x.d.ref) (V j) :=
      logarithmic_product x.d.smooth x.d.positive _ _
    unfold U
    rw [hh,← Finset.mul_sum,← mul_assoc,← pow_add,Nat.add_sub_of_le hi]
  rw [he]
  exact scaled_sum x.profile.toPositiveDensity x.d.smooth.continuous.measurable hr x.count x.budget hU

theorem initial_moment (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (I : Word) (hi : 0 < I.length)
    {r : ℝ} (hr : 1 < r) :
    ∃ C > (0:ℝ), ∀ x : Trial l L G H,
      Moment x.density (fun V => x.d.h ^ I.length * (joint I x.density V / x.density V)) r C := by
  have hm := (calculus l L G H).to_density 0 (f := shifted) (z := fun _ => 0)
    (fun y w => y.1.pos _) (fun y => vary_smooth y.1.smooth y.2) (log_moment hl hL G H)
    I hi r hr
  obtain ⟨C,hC,hc⟩ := hm
  refine ⟨C,hC,fun x => ?_⟩
  have he : (fun V : States x => normalized shifted (fun _ => 0) I ⟨x,V⟩) =
      fun V => joint I x.density V / x.density V := funext (normalized_product x.d.ref I)
  have he' (V : States x) := congrFun he V
  simp only [← he']
  exact hc x

end Trial
end FengWangKac.Sharp.Common
