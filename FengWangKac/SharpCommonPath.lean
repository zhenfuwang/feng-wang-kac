import FengWangKac.SharpCommonSample
import FengWangKac.SharpSmoothTransferData
import FengWangKac.SharpTailRefined

/-!
# Common translation estimates on the smoothed trajectory

The density at the first label is identified at each time by its
continuous representative. No choice of jointly measurable particle
representatives enters the argument.
-/

noncomputable section
open MeasureTheory Real Set
namespace FengWangKac.Sharp
open Common

variable {n : ℕ} {l L G H h p M T : ℝ} {u : ℝ → Velocity → ℝ}
  {P : ℝ → Configuration n → ℝ} {g : ℝ → Velocity → ℝ}

def commonExponent (l L p : ℝ) := lowerScale l L / 2 / conjExponent p
def commonTail (l L M : ℝ) := M + 2 * upperScale l L *
  ∫ v : Velocity, exp (-(lowerScale l L / 2) * ‖v‖^2)

theorem common_constants (hl : 0 < l) (hL : 0 < L) (hp : 1 < p) (hM : 0 < M) :
    0 < lowerScale l L ∧ 0 < upperScale l L ∧ 0 < commonExponent l L p ∧
    0 < commonTail l L M := by
  have ha : 0 < lowerScale l L := by unfold lowerScale; positivity
  have hb : 0 < upperScale l L := by unfold upperScale; positivity
  exact ⟨ha,hb,div_pos (half_pos ha) (HolderConjugate.conjExponent hp).symm.pos,
    add_pos_of_pos_of_nonneg hM (mul_nonneg (by positivity)
      (integral_nonneg fun _ => (exp_pos _).le))⟩

def Reference.datum (d : Reference l L G H u) (hh : 0 < h) (hh' : h ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) : Datum G H :=
  ⟨u t,d.diff t ht,(d.profile t ht).pos,d.flux t ht,h,hh,hh'⟩

theorem Reference.first_regular (d : Reference l L G H u) (hn : 1 ≤ n)
    (hh : 0 < h) (hh' : h ≤ 1) (hP : IsWeakKacSolution P)
    (h₀ : P 0 =ᵐ[volume] tensorDensity (smooth h (u 0))) : ∃ g, FirstRegular hn P g := by
  have hs := d.smoothed hh hh' 0 le_rfl
  obtain ⟨g,hg,_⟩ := (d.datum hh hh' 0 le_rfl).first_regular hs.lower hs.upper hs.profile hn hP h₀
  exact ⟨g,hg⟩

theorem Reference.sample (d : Reference l L G H u) (hn : 1 ≤ n)
    (hh : 0 < h) (hh' : h ≤ 1) (hb : (n:ℝ) * h^2 ≤ 1)
    (hp : 1 < p) (ha : AllPowers u T p M) (hP : IsWeakKacSolution P)
    (h₀ : P 0 =ᵐ[volume] tensorDensity (smooth h (u 0))) (hg : FirstRegular hn P g)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ∃ x : Sample (lowerScale l L) (upperScale l L) G H (commonExponent l L p)
        (commonTail l L M),
      x.now.h = h ∧ x.now.ref = smooth h (u t) ∧ x.g = g t := by
  have hs := d.smoothed hh hh' 0 le_rfl
  have ht' := d.smoothed hh hh' t ht.1
  let d₀ := d.datum hh hh' 0 le_rfl
  let d₁ := d.datum hh hh' t ht.1
  let x₀ : Trial (lowerScale l L) (upperScale l L) G H := ⟨n,hn,d₀,hs.profile,hb⟩
  have hw := transfer_law hs.lower hs.upper hn hs.profile hs.diff.continuous
    ht'.profile ht'.diff.continuous hP h₀ ht.1
  obtain ⟨_,_,_,hx⟩ := (ha hn P hP).2 _ hh hh' hb h₀
  obtain ⟨hi,hm⟩ := hx.moments t ht
  obtain ⟨hu,hv⟩ := first_gaussian hn hp hs.lower hw.pair ht'.profile hi hm (hg.repr t ht.1)
  have hp' : ∀ v, 0 ≤ g t v := by
    refine everywhere_le (f := fun _ => 0) continuous_const (hg.smooth t ht.1).continuous ?_
    filter_upwards [(oneVelocity_data hn hw.pair ht'.profile.toPositiveDensity).2.1,
      hg.repr t ht.1] with v hv he
    exact hv.trans_eq he.symm
  obtain ⟨q,hq,hc⟩ := d₀.first_regular hs.lower hs.upper hs.profile hn hP h₀
  have he : q t = g t := Measure.eq_of_ae_eq
    ((hq.repr t ht.1).trans (hg.repr t ht.1).symm)
    (hq.smooth t ht.1).continuous (hg.smooth t ht.1).continuous
  have hy := hc t ht.1 (fun v => g t v + d₁.ref v)
    ((hg.smooth t ht.1).continuous.add d₁.smooth.continuous)
    (fun v => add_pos_of_nonneg_of_pos (hp' v) (d₁.positive v))
    (fun v => (congrFun he v).trans_le (le_add_of_nonneg_right (d₁.positive v).le))
  rw [he] at hy
  exact ⟨⟨x₀,d₁,rfl,g t,hg.smooth t ht.1,hp',⟨hu,hv⟩,hy⟩,rfl,rfl,rfl⟩

end FengWangKac.Sharp
