import FengWangKac.BoltzmannPacketStrip

/-! # Moving cap centers along a latitude without changing their mass -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}

def third : Direction := ⟨EuclideanSpace.single 2 1,by simp⟩

def latitude (c t : ℝ) := axis c + t • (equator:Velocity) +
  √(1 - c^2 - t^2) • (third:Velocity)

def cap (e : Direction) (v : Velocity) (r : ℝ) :=
  {σ : Direction | dot e σ ∈ strip ∧ ‖(σ:Velocity)-v‖ ≤ r}

theorem latitude_continuous (c : ℝ) : Continuous (latitude c) := by
  unfold latitude
  fun_prop

theorem pole_third : dot pole third = 0 := by
  simp [dot,pole,third,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]

theorem equator_third : dot equator third = 0 := by
  simp [dot,equator,third,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]

theorem latitude_x (c t : ℝ) : coord (latitude c t) = c := by
  rw [latitude,coord_add,coord_add,axis_coord,coord_smul,coord_smul]
  change c + t*dot pole equator + _*dot pole third = c
  rw [pole_equator,pole_third]
  ring

theorem latitude_y (c t : ℝ) : ⟪(equator:Velocity),latitude c t⟫_ℝ = t := by
  have he : ⟪(equator:Velocity),(pole:Velocity)⟫_ℝ = 0 := (real_inner_comm _ _).trans pole_equator
  rw [latitude,axis,inner_add_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right,he,real_inner_self_eq_norm_sq,unit_norm,
    (show ⟪(equator:Velocity),(third:Velocity)⟫_ℝ = 0 from equator_third)]
  ring

theorem latitude_norm (hc : c ∈ strip) (ht : t ∈ Icc (0:ℝ) (1/4)) : ‖latitude c t‖ = 1 := by
  have hx : 0 ≤ 1 - c^2 - t^2 := by
    linarith only [pow_le_pow_left₀ hc.1 hc.2 2,pow_le_pow_left₀ ht.1 ht.2 2]
  have he : ‖latitude c t‖^2 = 1 := by
    unfold latitude axis
    rw [norm_add_sq_real,norm_add_sq_real,inner_add_left]
    simp only [norm_smul,unit_norm,mul_one,Real.norm_eq_abs,sq_abs,sq_sqrt hx,
      real_inner_smul_left,real_inner_smul_right,
      (show ⟪(pole:Velocity),(equator:Velocity)⟫_ℝ = 0 from pole_equator),
      (show ⟪(pole:Velocity),(third:Velocity)⟫_ℝ = 0 from pole_third),
      (show ⟪(equator:Velocity),(third:Velocity)⟫_ℝ = 0 from equator_third)]
    ring
  nlinarith [norm_nonneg (latitude c t)]

theorem cap_meas (e : Direction) (v : Velocity) (r : ℝ) : MeasurableSet (cap e v r) :=
  ((measurable_dot e) measurableSet_Icc).inter (measurableSet_le
    (show Measurable (fun σ : Direction => ‖(σ:Velocity) - v‖) by fun_prop) measurable_const)

theorem cap_move (hc : dot e d ∈ strip) (b : Angular) (r : ℝ)
    (ht : t ∈ Icc (0:ℝ) (1/4)) :
    rays b e (cap e d r) = rays b pole (cap pole (latitude (dot e d) t) r) := by
  obtain ⟨U,hu,hv⟩ := pair_frame ((unit_norm e).trans (unit_norm pole).symm)
    ((unit_norm d).trans (latitude_norm hc ht).symm) (latitude_x (dot e d) t).symm
  have hx (σ : Direction) : dot pole (rotate U σ) = dot e σ := by
    change ⟪(pole:Velocity),frameMap U σ⟫_ℝ = _
    rw [← hu,LinearIsometryEquiv.inner_map_map]
    rfl
  have hy (σ : Direction) : rotate U σ ∈ cap pole (latitude (dot e d) t) r ↔ σ ∈ cap e d r := by
    simp only [cap,mem_setOf_eq,hx]
    change (_ ∧ ‖frameMap U σ - latitude (dot e d) t‖ ≤ r) ↔ _
    rw [← hv,← map_sub,LinearIsometryEquiv.norm_map]
  rw [rays_apply b _ (cap_meas _ _ _),rays_apply b _ (cap_meas _ _ _),
    ← lintegral_indicator (cap_meas _ _ _),← lintegral_indicator (cap_meas _ _ _)]
  refine Eq.trans ?_ ((turn_preserving (frameMap U)).lintegral_comp_emb
    (turn (frameMap U)).measurableEmbedding _)
  apply lintegral_congr
  intro σ
  change _ = (cap pole (latitude (dot e d) t) r).indicator (fun x : Direction => ENNReal.ofReal (b (dot pole x))) (rotate U σ)
  by_cases h : σ ∈ cap e d r
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem ((hy σ).mpr h),hx]
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt (hy σ).mp h)]

end Packets

end FengWangKac.Boltzmann
