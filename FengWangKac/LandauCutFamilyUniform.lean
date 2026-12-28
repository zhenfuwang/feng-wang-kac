import FengWangKac.LandauCutFamilyDecay

/-! # Choosing one tail with global density, curvature and diffusion bounds -/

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
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

namespace Family
variable {F : Family a B T f} {times : ℕ → ℝ}

structure Uniform (F : Family a B T f) (K L C : ℝ) : Prop where
  size : 0 < K
  trace_pos : 0 < L
  first_pos : 0 < C
  decay : ∀ n, ∀ t ∈ Icc 0 (F.stop n), Decay 2 4 K (F.flow n t)
  trace : ∀ n, TraceBound (SmoothProfile.radius (F.index n)) (F.flow n) (F.stop n) L
  first : ∀ n, ∀ t ∈ Icc 0 (F.stop n), First (SmoothProfile.radius (F.index n)) (F.flow n t) C

theorem Uniform.subsequence (h : Uniform F K L C) (hφ : StrictMono φ) :
    Uniform (F.subsequence hφ) K L C :=
  ⟨h.size,h.trace_pos,h.first_pos,fun _ => h.decay _,fun _ => h.trace _,fun _ => h.first _⟩

theorem uniform (hf : InitialDensity a f) (hb : a.L₀ < B) (ht : 0 < T) :
    ∃ (F : Family a B T f) (K L C : ℝ), Uniform F K L C := by
  obtain ⟨F⟩ := family hf hb ht
  obtain ⟨K,hK,h⟩ := F.decay (by decide : 3 ≤ 4)
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have hi : StrictMono (fun n => n+N) := fun _ _ he => Nat.add_lt_add_right he _
  let G := F.subsequence hi
  have hg (n) : ∀ t ∈ Icc 0 (G.stop n), Decay 2 4 K (G.flow n t) :=
    hN (n+N) (Nat.le_add_left _ _)
  obtain ⟨C,hC,hc⟩ := entry_first hK
  have := cost_nonneg
  refine ⟨G,K,3*K*cost+1,C,hK,by positivity,hC,hg,?_,?_⟩
  · intro n t ht x S hs
    exact (hs.trace (G.solves n).core ((G.solves n).smooth ht).continuous
      ((hg n t ht).bounded (by decide))).trans (le_add_of_nonneg_right zero_le_one)
  · intro n t ht
    have := (G.solves n).radius
    exact hc (G.solves n).core (by positivity) ((G.solves n).data _ ht).support
      ((G.solves n).smooth ht).continuous
      ((hg n t ht).weaken le_rfl (by decide : 3 ≤ 4) [] (by simp))

end Family

end Cut

end Landau

end FengWangKac
