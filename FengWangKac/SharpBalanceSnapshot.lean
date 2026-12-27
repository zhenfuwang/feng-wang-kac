import FengWangKac.SharpBalanceFrame
import FengWangKac.SharpBalanceObservable
import FengWangKac.SharpFirstRealization

/-! # Realizing the analytic estimates at almost every time -/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux Cross Common

variable {N r : ℕ} {hn : 1 ≤ N} {l L G H p M K d a b h T t η : ℝ}
  {u g : ℝ → Velocity → ℝ} {P : ℝ → Configuration N → ℝ}
  {A : ℝ → Configuration N → Configuration N}

structure Snapshot (l L G H p M : ℝ) (r : ℕ)
    (g f : Velocity → ℝ) (P : Configuration N → ℝ) (A : Configuration N → Configuration N) :
    Prop where
  frame : ∃ R, Frame (lowerScale l L) (upperScale l L) (2*G) (curvatureScale G H) p M r f P R A
  test : Tests P g f
  tail : Tail (g+f) (commonExponent l L p) (commonTail l L M)
  hardy : Hardy (g+f) (hardyCost (lowerScale l L) (upperScale l L) (2*G))
  smoothG : ContDiff ℝ ∞ g
  smoothF : ContDiff ℝ ∞ f

theorem snapshots (e : First.Evolution hn P A g (fun t => smooth h (u t)) (First.refFlux h u) T)
    (d : Reference l L G H u) (hp : 1 < p) (hp' : p ≤ 2) (hM : 0 < M)
    (ha : AllPowers u T p M) (hh : 0 < h) (hh' : h ≤ 1) (hr : (N:ℝ) * h^2 ≤ 1)
    (hw : GlobalPowerEstimate P (fun t => tensorDensity (smooth h (u t)))
      (fun t => shiftScore (smooth h (u t)) (A t)) T p M)
    (ho : 0 < r) (ho' : 2-p + (r:ℝ)⁻¹ ≤ 1) (hs : 8*(8*(r:ℝ)+4) ≤ ↑(N/3)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      Snapshot l L G H p M r (g t) (smooth h (u t)) (P t) (A t) := by
  obtain ⟨hl,hL,hc,hQ⟩ := common_constants d.lower d.upper hp hM
  have z := d.smoothed hh hh' 0 le_rfl
  have hz := z.regular.of_le (by simp : (1 : WithTop ℕ∞) ≤ 1+1)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,e.scores.spatial,hw.spatial] with t ht hA hd
  have ht' := Ioc_subset_Icc_self ht
  have y := d.smoothed hh hh' t ht'.1
  have hf := smooth_contDiff (d.diff t ht'.1).continuous hh
  have hg := e.regular.smooth t ht'.1
  have he := e.regular.repr t ht'.1
  obtain ⟨ig,hg',_⟩ := e.data t ht'.1
  obtain ⟨x,_,hx,hy⟩ := d.sample hn hh hh' hr hp ha e.scores.weak e.initial e.regular t ht'
  have hm : Tail (g t + smooth h (u t)) (commonExponent l L p) (commonTail l L M) := by
    rw [← hy,← hx]
    exact x.tail
  have hi : Integrable (fun v =>
      ‖First.phi (g t) (smooth h (u t)) v‖^8 * (g t + smooth h (u t)) v) := by
    rw [← hy,← hx]
    exact sample_eighth hl hL hc hQ x
  have w := e.transfer t ht'.1
  have j := tests hn w.pair y.profile.toPositiveDensity hf he hg hg' hc hm hi
  have hu := uniform_hardy hl hL z.profile hz z.flux hn e.scores.weak e.initial ht'.1 he
    hg ig hg' y.profile hf y.flux
  have hv := uniform_particle hl hL z.profile hz z.flux hn e.scores.weak e.initial ht'.1
  have hb := Skew.bracket_small_power (by decide : 2 ≤ 8) ig hg' j.velocity
  have hfr := frame_exists y w hA.1 ⟨_,sqrt_nonneg _,hv⟩ hn he hb hp hp' ho ho' hs
    (hw.moments t ht') hd
  exact ⟨hfr,j,hm,hu,hg,hf⟩

end FengWangKac.Sharp.Balance
