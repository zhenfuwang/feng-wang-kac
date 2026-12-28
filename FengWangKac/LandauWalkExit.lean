import FengWangKac.LandauWalkLimit

/-! # A strict initial gap excludes an instantaneous stop -/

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

namespace Limit

variable (Z : Limit 𝓜 B T f)

theorem hit (ht : Z.τ < T) : ∃ x, ‖x‖ ≤ R ∧ Z.u Z.τ x = B := by
  classical
  have hs := Z.stopping.add Z.fine
  rw [add_zero] at hs
  have he : ∀ᶠ n in atTop, (Z.p n).stop + (Z.p n).dt ≤ T :=
    (hs.eventually (gt_mem_nhds ht)).mono fun _ hh => le_of_lt hh
  choose! y hy using fun n => (Z.p n).crossing
  have hb : ∀ᶠ n in atTop, y n ∈ closedBall (0:Velocity) R :=
    he.mono fun n hn => by simpa using (hy n hn).1
  obtain ⟨x,hx,φ,hφ,hc⟩ := (isCompact_closedBall _ _).tendsto_subseq' hb.frequently
  have hd := Z.moving (s := fun n => (Z.p (φ n)).stop) hφ.tendsto_atTop Z.time
    (fun n => (Z.p (φ n)).stop_mem) (Z.stopping.comp hφ.tendsto_atTop) hc
  refine ⟨x,by simpa using hx,le_antisymm (Z.range Z.time x).2 (ge_of_tendsto hd ?_)⟩
  filter_upwards [hφ.tendsto_atTop.eventually he] with n hn
  rw [Mesh.curve,Mesh.after _ le_rfl]
  exact (hy _ hn).2

theorem positive : 0 < Z.τ := by
  rcases Z.time.1.eq_or_lt with h|h
  · obtain ⟨x,_,hx⟩ := Z.hit (h ▸ Z.start.time)
    rw [← h,Z.initial] at hx
    exact ((Z.start.strict x).ne hx).elim
  exact h

end Limit

end Walk

end Landau

end FengWangKac
