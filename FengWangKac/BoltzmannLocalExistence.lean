import FengWangKac.BoltzmannLocalEvolution

/-! # Local existence from Maxwellian data for very soft potentials -/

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

/-- A conservative solution on a positive time interval with one Maxwellian weight. -/
structure RegularEvolution (b : Angular) (γ a : ℝ) (g : Velocity → ℝ) where
  T : ℝ
  m : ℝ
  L : ℝ
  u : ℝ → Velocity → ℝ
  time_pos : 0 < T
  initial : u 0 = g
  solution : SoftSolution b γ u T a m L
  conserved : ∀ t ∈ Icc 0 T, SameMoments (u t) g

theorem local_existence_of_cubic (hb : PowerAngles b β ν θ c C) (hγ : VerySoft γ)
    (ha : 0 < a) (hf : Cubic f m L) (hm : ∫ v, dressed a f v = 1) :
    Nonempty (RegularEvolution b γ a (dressed a f)) := by
  obtain ⟨D⟩ := localData_exists hb hγ ha hf
  obtain ⟨U⟩ := D.limit_exists
  exact ⟨⟨D.T,D.m,9*D.L,U.density,D.time_pos,U.density_zero,U.solution hm,
    fun _ => U.moments⟩⟩

theorem cubic_of_bounded (hs : ContDiff ℝ 3 f) (hp : ∃ m > 0, ∀ v, m ≤ f v)
    (hd : ∀ I : Word, I.length ≤ 3 → ∃ B : ℝ, ∀ v, |partialD I f v| ≤ B) :
    ∃ m L, Cubic f m L := by
  obtain ⟨m,hm,hl⟩ := hp
  have hb (I : Word) : ∃ B : ℝ, I.length ≤ 3 → ∀ v, |partialD I f v| ≤ B := by
    by_cases hi : I.length ≤ 3
    · obtain ⟨B,hB⟩ := hd I hi
      exact ⟨B,fun _ => hB⟩
    exact ⟨0,fun he => (hi he).elim⟩
  choose B hB using hb
  refine ⟨m,1+∑ I ∈ wordsThrough 3, |B I|,hm,
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _),hl,hs,?_⟩
  intro I hi v
  refine (hB I hi v).trans ((le_abs_self _).trans ?_)
  exact (Finset.single_le_sum (f := fun I => |B I|) (fun _ _ => abs_nonneg _)
    (mem_wordsThrough.mpr hi)).trans (le_add_of_nonneg_left one_pos.le)

/-- The local existence theorem. Bounded continuous third derivatives suffice. -/
theorem local_existence (hb : PowerAngles b β ν θ c C) (hγ : VerySoft γ)
    (ha : 0 < a) (hm : ∫ v, dressed a f v = 1)
    (hp : ∃ m > 0, ∀ v, m ≤ f v) (hs : ContDiff ℝ 3 f)
    (hd : ∀ I : Word, I.length ≤ 3 → ∃ B : ℝ, ∀ v, |partialD I f v| ≤ B) :
    Nonempty (RegularEvolution b γ a (dressed a f)) := by
  obtain ⟨_,_,hc⟩ := cubic_of_bounded hs hp hd
  exact local_existence_of_cubic hb hγ ha hc hm

end FengWangKac.Boltzmann
