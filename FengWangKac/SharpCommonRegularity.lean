import FengWangKac.SharpCommonPath
import FengWangKac.SharpCommonOrder

/-!
# Regularity from common translations

Uniform estimates in Section 5.1 for the sum density, its logarithm,
the smoothed reference logarithm and each component of the relative
score. Every constant is chosen before the solution, time, smoothing
scale and particle count. The bounds hold through the initial time.
-/

noncomputable section
open MeasureTheory Real Set
namespace FengWangKac.Sharp
open HigherBernstein Common

variable {n : ℕ} {l L G H h p M T c r : ℝ} {u : ℝ → Velocity → ℝ}
  {P : ℝ → Configuration n → ℝ} {g : ℝ → Velocity → ℝ}

structure LogMoments (s ρ : Velocity → ℝ) (h : ℝ) (I : Word) (r C : ℝ) : Prop where
  sum : Moment s (fun v => h^I.length * partialD I (logDensity s) v) r C
  reference : Moment s (fun v => h^I.length * partialD I (logDensity ρ) v) r C
  norm : weightedNorm s (partialD I (logDensity s)) r +
    weightedNorm s (partialD I (logDensity ρ)) r ≤ 2 * C^r⁻¹ / h^I.length

theorem log_moments (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c) (hM : 0 < M)
    (I : Word) (hi : 0 < I.length) (hr : 1 ≤ r) :
    ∃ C > (0:ℝ), ∀ x : Sample l L G H c M, LogMoments x.sum x.now.ref x.now.h I r C := by
  have ht : 1 < r+1 := by linarith
  obtain ⟨A,hA,ha⟩ := Sample.logarithm hl hL G H hc hM I hi _ ht
  obtain ⟨B,hB,hb⟩ := Sample.ref_logarithm hc hM l L G H I hi _ ht
  refine ⟨A+B+M,by positivity,fun x => ?_⟩
  have hs := fun v => (x.positive v).le
  have hm := x.sum_smooth.continuous.measurable
  have hu := ((ha x).reduce hr hc hs hm x.tail).enlarge (show A+M ≤ A+B+M by linarith)
  have hv := ((hb x).reduce hr hc hs hm x.tail).enlarge (show B+M ≤ A+B+M by linarith)
  refine ⟨hu,hv,?_⟩
  have hr₀ := zero_lt_one.trans_le hr
  rw [two_mul,add_div]
  exact add_le_add (hu.unscale x.now.small hr₀ hs).2 (hv.unscale x.now.small hr₀ hs).2

theorem smder (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hp : 1 < p) (hM : 0 < M)
    (I : Word) (hi : 0 < I.length) (hr : 1 ≤ r) :
    ∃ C > (0:ℝ), ∀ u T, Reference l L G H u → AllPowers u T p M →
    ∀ {n : ℕ} (hn : 1 ≤ n), ∀ h : ℝ, 0 < h → h ≤ 1 → (n:ℝ)*h^2 ≤ 1 →
    ∀ P : ℝ → Configuration n → ℝ, IsWeakKacSolution P →
    P 0 =ᵐ[volume] tensorDensity (smooth h (u 0)) →
    ∀ g, FirstRegular hn P g → ∀ t ∈ Icc 0 T,
      let ρ := smooth h (u t)
      let s := fun v => g t v + ρ v
      Tail s (commonExponent l L p) (commonTail l L M) ∧ LogMoments s ρ h I r C := by
  obtain ⟨ha,hb,hc,hd⟩ := common_constants hl hL hp hM
  obtain ⟨C,hC,he⟩ := log_moments ha hb G H hc hd I hi hr
  refine ⟨C,hC,?_⟩
  intro u T d hu n hn h hh hh' hs P hP h₀ g hg t ht
  obtain ⟨x,hx,hy,hz⟩ := d.sample hn hh hh' hs hp hu hP h₀ hg t ht
  dsimp only
  rw [← hz,← hy,← hx]
  exact ⟨x.tail,he x⟩

theorem smder_score (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hp : 1 < p) (hM : 0 < M)
    (I : Word) (i : Fin 3) (hr : 1 ≤ r) :
    ∃ C > (0:ℝ), ∀ u T, Reference l L G H u → AllPowers u T p M →
    ∀ {n : ℕ} (hn : 1 ≤ n), ∀ h : ℝ, 0 < h → h ≤ 1 → (n:ℝ)*h^2 ≤ 1 →
    ∀ P : ℝ → Configuration n → ℝ, IsWeakKacSolution P →
    P 0 =ᵐ[volume] tensorDensity (smooth h (u 0)) →
    ∀ g, FirstRegular hn P g → ∀ t ∈ Icc 0 T,
      let ρ := smooth h (u t)
      let s := fun v => g t v + ρ v
      let φ := fun v => logGradient s v - logGradient ρ v
      Moment s (fun v => h^(I.length+1) * partialD I (fun w => φ w i) v) r C := by
  obtain ⟨ha,hb,hc,hd⟩ := common_constants hl hL hp hM
  obtain ⟨C,hC,he⟩ := Sample.relative_score ha hb G H hc hd I i (r+1) (by linarith)
  refine ⟨_,add_pos hC hd,?_⟩
  intro u T d hu n hn h hh hh' hs P hP h₀ g hg t ht
  obtain ⟨x,hx,hy,hz⟩ := d.sample hn hh hh' hs hp hu hP h₀ hg t ht
  dsimp only
  rw [← hz,← hy,← hx]
  exact (he x).reduce hr hc (fun v => (x.positive v).le)
    x.sum_smooth.continuous.measurable x.tail

end FengWangKac.Sharp
