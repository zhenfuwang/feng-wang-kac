import FengWangKac.BoltzmannPacketLatitude

/-! # Averaging a moving spherical cap in a transverse coordinate -/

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

def arcWindow (c r : ℝ) := arcStrip ∩ Icc (arccos c - 4*r) (arccos c + 4*r)

theorem arcWindow_meas (c r : ℝ) : MeasurableSet (arcWindow c r) :=
  measurableSet_Icc.inter measurableSet_Icc

theorem cap_coord (hc : c ∈ strip) (hσ : σ ∈ cap pole (latitude c t) r) :
    σ ∈ directions pole (arcWindow c r) ∧ t ∈ Icc (dot equator σ-r) (dot equator σ+r) := by
  have hx : |dot pole σ - c| ≤ r := by
    have h := coord_lip (σ:Velocity) (latitude c t)
    rw [latitude_x] at h
    exact h.trans hσ.2
  have hy := abs_real_inner_le_norm (equator:Velocity) ((σ:Velocity)-latitude c t)
  rw [unit_norm,one_mul,inner_sub_right,latitude_y] at hy
  have ht := abs_le.mp (hy.trans hσ.2)
  have hv := abs_le.mp ((strip_width hσ.1 hc).trans
    (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 4)))
  refine ⟨⟨strip_angle hσ.1,?_,?_⟩,?_⟩
  · linarith only [hv.1]
  · linarith only [hv.2]
  unfold dot
  constructor <;> linarith only [ht.1,ht.2]

theorem cap_average (hc : dot e d ∈ strip) (b : Angular) (r : ℝ) :
    rays b e (cap e d r) * ENNReal.ofReal (1/4) ≤
      ENNReal.ofReal (2*r) * rays b pole (directions pole (arcWindow (dot e d) r)) := by
  let J := Icc (0:ℝ) (1/4)
  let ρ := (volume : Measure ℝ).restrict J
  let X := {p : ℝ × Direction | p.2 ∈ cap pole (latitude (dot e d) p.1) r}
  let Y := directions pole (arcWindow (dot e d) r)
  have hm : MeasurableSet X := by
    have he : MeasurableSet {p : ℝ × Direction | dot pole p.2 ∈ strip} :=
      ((measurable_dot pole).comp measurable_snd) (show MeasurableSet strip from measurableSet_Icc)
    have hn : Measurable (fun p : ℝ × Direction =>
        ‖(p.2:Velocity)-latitude (dot e d) p.1‖) :=
      ((measurable_subtype_coe.comp measurable_snd).sub
        ((latitude_continuous _).measurable.comp measurable_fst)).norm
    exact he.inter (measurableSet_le hn measurable_const)
  have hY : MeasurableSet Y := directions_meas _ (arcWindow_meas _ _)
  refine le_trans (b := (ρ.prod (rays b pole)) X) ?_ ?_
  · rw [Measure.prod_apply hm]
    have hρ : ρ univ = ENNReal.ofReal (1/4) := by
      rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
    rw [← hρ,← lintegral_const]
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Icc)] with t ht
    exact cap_move hc b r ht
  rw [Measure.prod_apply_symm hm,← setLIntegral_const,← lintegral_indicator hY]
  refine lintegral_mono fun σ => ?_
  by_cases hy : σ ∈ Y
  · rw [Set.indicator_of_mem hy]
    refine le_trans (measure_mono (t := Icc (dot equator σ-r) (dot equator σ+r))
      (fun _ ht => (cap_coord hc ht).2)) ?_
    refine le_trans (Measure.restrict_le_self _) ?_
    rw [Real.volume_Icc,show dot equator σ+r - (dot equator σ-r) = 2*r by ring]
  have hz : (fun t => (t,σ)) ⁻¹' X = ∅ := Set.eq_empty_of_forall_notMem
    fun _ ht => hy (cap_coord hc ht).1
  rw [hz,measure_empty]
  exact zero_le _

end Packets

end FengWangKac.Boltzmann
