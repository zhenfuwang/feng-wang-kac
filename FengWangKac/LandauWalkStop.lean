import FengWangKac.LandauWalkMesh

/-! # Construct the first crossing on arbitrarily fine time grids -/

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

theorem mesh_exists (𝓜 : Model R) (h : Start R B T f) (hd : 0 < δ) (hs : δ ≤ 1)
    (hb : δ*B ≤ 1) : ∃ p : Mesh 𝓜 B T f, p.dt = δ := by
  classical
  let u (j : ℕ) := (step 𝓜 δ)^[j] f
  let stop (j : ℕ) := T < ((j:ℝ)+1)*δ ∨ ∃ x, B ≤ u j x
  have hex : ∃ j, stop j :=
    ⟨⌊T/δ⌋₊,Or.inl ((div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _))⟩
  have hh : ∀ j, j < Nat.find hex → ¬ stop j := fun _ hj => Nat.find_min hex hj
  have ht : ∀ j, j = Nat.find hex → (j:ℝ)*δ ≤ T := by
    rintro (_|j) hj
    · simpa using h.time.le
    have ha : ((j:ℝ)+1)*δ ≤ T := le_of_not_gt (fun e => hh j (by omega) (Or.inl e))
    simpa using ha
  refine ⟨⟨δ,Nat.find hex,u,h,hd,hs,hb,ht _ rfl,rfl,?_,?_,Nat.find_spec hex⟩,rfl⟩
  · intro j _
    exact Function.iterate_succ_apply' _ _ _
  exact fun j hj x => lt_of_not_ge fun hx => hh j hj (Or.inr ⟨x,hx⟩)

theorem fine_meshes (𝓜 : Model R) (h : Start R B T f) :
    ∃ p : ℕ → Mesh 𝓜 B T f, Tendsto (fun n => (p n).dt) atTop (𝓝 0) := by
  let δ (n : ℕ) : ℝ := min (1/((n:ℝ)+1)) (1/B)
  have hd (n) : 0 < δ n := by have := h.level; unfold δ; positivity
  have hs (n) : δ n ≤ 1 := (min_le_left _ _).trans
    (div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hb (n) : δ n * B ≤ 1 := (le_div_iff₀ h.level).mp (min_le_right _ _)
  choose p hp using fun n => mesh_exists 𝓜 h (hd n) (hs n) (hb n)
  refine ⟨p,?_⟩
  simp_rw [hp]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hd n).le) (fun _ => min_le_left _ _)

end Walk

end Landau

end FengWangKac
