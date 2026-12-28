import FengWangKac.LandauCutFrozen

/-! # Simultaneous extraction of the stopping time and the velocity density -/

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

structure Extraction (a : InitialBounds) (B T : ℝ) (f : Velocity → ℝ) where
  family : Family a B T f
  K : ℝ
  L : ℝ
  C : ℝ
  uniform : family.Uniform K L C
  τ : ℝ
  horizon : τ ∈ Icc 0 T
  stop_limit : Tendsto family.stop atTop (𝓝 τ)
  u : ℝ → Velocity → ℝ
  values : ∀ t x, Tendsto (fun n => family.frozen n t x) atTop (𝓝 (u t x))

theorem extract (hf : InitialDensity a f) (hb : a.L₀ < B) (ht : 0 < T) :
    Nonempty (Extraction a B T f) := by
  obtain ⟨F,K,L,C,h⟩ := Family.uniform hf hb ht
  let v (n) (z : ℝ × Velocity) := F.frozen n z.1 z.2
  have hu (n z) : |v n z| ≤ B := F.frozen_bound _ _ _
  have hm (n z w) : |v n z - v n w| ≤ Family.modulus K C * dist z w + 0 := by
    rw [add_zero]
    exact h.modulus_bound n _ _ _ _
  obtain ⟨φ,hφ,g,hg⟩ := Boltzmann.approximate_compactness
    (tendsto_const_nhds (x := (0:ℝ))) h.modulus_pos hu hm
  obtain ⟨τ,ht',ι,hι,he⟩ := isCompact_Icc.tendsto_subseq
    (fun n => Ioc_subset_Icc_self (F.solves (φ n)).time)
  exact ⟨F.subsequence (hφ.comp hι),K,L,C,h.subsequence (hφ.comp hι),
    τ,ht',he,fun t x => g (t,x),fun t x => (hg (t,x)).comp hι.tendsto_atTop⟩

end Cut

end Landau

end FengWangKac
