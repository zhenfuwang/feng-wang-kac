import FengWangKac.LandauWalkModulus
import FengWangKac.BoltzmannGridCompact

/-! # Simultaneous extraction of the stopping time and the density -/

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
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}
variable {μ : Measure Velocity} {g₀ g₁ : Velocity → Velocity → ℝ}
variable {𝓜 : Model R}

structure Limit (𝓜 : Model R) (B T : ℝ) (f : Velocity → ℝ) where
  p : ℕ → Mesh 𝓜 B T f
  u : ℝ → Velocity → ℝ
  τ : ℝ
  time : τ ∈ Icc 0 T
  fine : Tendsto (fun n => (p n).dt) atTop (𝓝 0)
  stopping : Tendsto (fun n => (p n).stop) atTop (𝓝 τ)
  value : ∀ t ∈ Icc 0 T, ∀ x, Tendsto (fun n => (p n).curve t x) atTop (𝓝 (u t x))

set_option maxHeartbeats 800000 in
theorem compactness (𝓜 : Model R) (h : Start R B T f) :
    Nonempty (Limit 𝓜 B T f) := by
  obtain ⟨p,hp⟩ := fine_meshes 𝓜 h
  obtain ⟨C,hC,hc⟩ := modulus 𝓜 h
  let Z := (Icc (0:ℝ) T) × Velocity
  haveI : Nonempty (Icc (0:ℝ) T) := ⟨⟨0,left_mem_Icc.mpr h.time.le⟩⟩
  let F (n : ℕ) (z : Z) := (p n).curve z.1.val z.2
  have hb (n) (z : Z) : |F n z| ≤ B + growth B :=
    ((p n).capped ((p n).index_le _)).bound _
  have hm (n) (z w : Z) :
      |F n z - F n w| ≤ C * dist z w + C*(p n).dt :=
    hc _ _ _ z.1.property.1 w.1.property.1 _ _
  have hd : Tendsto (fun n => C*(p n).dt) atTop (𝓝 0) := by simpa using hp.const_mul C
  obtain ⟨φ,hφ,g,hg⟩ := Boltzmann.approximate_compactness hd hC hb hm
  obtain ⟨τ,ht,ι,hι,he⟩ := isCompact_Icc.tendsto_subseq
    (fun n => (p (φ n)).stop_mem)
  let u (t : ℝ) (x : Velocity) := if ht : t ∈ Icc 0 T then g (⟨t,ht⟩,x) else f x
  refine ⟨⟨fun n => p (φ (ι n)),u,τ,ht,hp.comp (hφ.tendsto_atTop.comp hι.tendsto_atTop),
    he,?_⟩⟩
  intro t ht x
  rw [show u t x = g (⟨t,ht⟩,x) by exact dif_pos ht]
  exact (hg (⟨t,ht⟩,x)).comp hι.tendsto_atTop

end Walk

end Landau

end FengWangKac
