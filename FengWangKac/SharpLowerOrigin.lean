import FengWangKac.SharpLowerPairControl

/-! # A joint limit as the time decreases to zero and the particle count increases -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}

structure Sample (u : ℝ → Velocity → ℝ) where
  n : ℕ
  size : 2 ≤ n
  t : ℝ
  time : t ∈ Icc 0 1
  P : ℝ → Configuration n → ℝ
  weak : IsWeakKacSolution P
  initial : P 0 =ᵐ[volume] tensorDensity (u 0)

namespace Sample

variable (s : Sample u)

theorem pos : 0 < s.n := lt_of_lt_of_le (by decide : 0 < 2) s.size
theorem cast_pos : 0 < (s.n:ℝ) := Nat.cast_pos.mpr s.pos
theorem cast_one : 1 ≤ (s.n:ℝ) := by exact_mod_cast s.pos
def density := s.P s.t
def ref := u s.t
def entropy := totalEntropy s.density (tensorDensity s.ref)
def error (K : Velocity × Velocity → ℝ) :=
  ((s.n:ℝ)-1) * pairGap s.size s.density s.ref K

end Sample

/-- Neighborhoods impose one lower threshold on n and one upper threshold
on time. Neither threshold can depend on the weak solution. -/
def origin (u : ℝ → Velocity → ℝ) : Filter (Sample u) :=
  comap (fun s => (s.n,s.t)) (atTop ×ˢ 𝓝 (0:ℝ))

theorem count_limit (u : ℝ → Velocity → ℝ) :
    Tendsto Sample.n (origin u) atTop :=
  (show Tendsto (fun s => (s.n,s.t)) (origin u) (atTop ×ˢ 𝓝 (0:ℝ)) from
    tendsto_comap).fst

theorem time_limit (u : ℝ → Velocity → ℝ) :
    Tendsto Sample.t (origin u) (𝓝 (0:ℝ)) :=
  (show Tendsto (fun s => (s.n,s.t)) (origin u) (atTop ×ˢ 𝓝 (0:ℝ)) from
    tendsto_comap).snd

theorem uniform_interval {Q : Sample u → Prop} (h : ∀ᶠ s in origin u, Q s) :
    ∃ m : ℕ, ∃ δ > (0:ℝ), ∀ s : Sample u, m ≤ s.n → s.t ≤ δ → Q s := by
  obtain ⟨S,hS,hsub⟩ := mem_comap.mp h
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp hS
  obtain ⟨m,hm⟩ := mem_atTop_sets.mp hA
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨m,ε/2,by positivity,fun s hn ht => ?_⟩
  refine hsub (hAB (show (s.n,s.t) ∈ A ×ˢ B from ⟨hm _ hn,he ?_⟩))
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg s.time.1]
  linarith only [hε,ht]

/-- Input estimates already available before testing the short-time weak equation. -/
structure Control (l L D p M J : ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  window : Window l L D p M 1 u
  cost : 0 ≤ J
  hardy : ∀ s : Sample u, PairHardy s.density J
  entropy : Tendsto Sample.entropy (origin u) (𝓝 0)
  continuity : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ)

theorem Control.bounds (h : Control l L D p M J u) (s : Sample u) :
    Bounds l L D p M s.density s.ref :=
  h.window.bounds s.pos s.P s.weak s.initial s.t s.time

theorem small_entropy {b : ℝ} (h : ∀ s : Sample u,
    0 ≤ s.entropy ∧ s.entropy ≤ b * (s.t + 1 / s.n)) :
    Tendsto Sample.entropy (origin u) (𝓝 0) := by
  have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (count_limit u)
  have ht := ((time_limit u).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hc)).const_mul b
  rw [add_zero,mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun s => (h s).1) (fun s => (h s).2)

end FengWangKac.Sharp.Lower
