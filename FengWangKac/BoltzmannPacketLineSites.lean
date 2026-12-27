import FengWangKac.BoltzmannPacketSeries

/-! # Center measures for the long packet and its short partner -/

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
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}
variable {N j₁ m₁ : ℕ} {w₀ f₁ f₂ f₃ : ℝ → Velocity → ℝ} {P₀ P₃ : ℝ → Velocity → E}
variable {x₃ : Velocity} {b₀' : ℝ}
variable {Λ Λ₁ Λ₂ : Measure (ℝ × Velocity)} {a₁ : ℝ × Velocity}

def atLine (R s : ℝ) := (R,axis s)

theorem atLine_measurable (R : ℝ) : Measurable (atLine R) :=
  measurable_const.prodMk continuous_axis.measurable

def lineSites (R : ℝ) : Measure (ℝ × Velocity) :=
  (centers R).map (atLine R) + Measure.dirac (atLine R (-R))

instance lineSites_finite (R : ℝ) : IsFiniteMeasure (lineSites R) := by
  unfold lineSites
  infer_instance

theorem lineSites_mass (hR : 0 < R) : (lineSites R).real univ = 2 := by
  haveI := centers_probability hR
  rw [Measure.real,lineSites,Measure.add_apply,Measure.map_apply (atLine_measurable R)
    MeasurableSet.univ,preimage_univ,measure_univ,Measure.dirac_apply_of_mem (mem_univ _)]
  norm_num

theorem measurable_site : MeasurableSet {x | Site x} := by
  have he : {x | Site x} = {x : ℝ × Velocity | 0 ≤ x.1} ∩
      ({x : ℝ × Velocity | ‖x.2‖ ≤ x.1 + 8} ∩ {x : ℝ × Velocity | x.1 ≤ 2*‖x.2‖}) := by
    ext x
    exact ⟨fun (h : Site x) => ⟨h.scale,h.upper,h.lower⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  exact he ▸ (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop)))

theorem lineSites_support (hR : 0 < R) : ∀ᵐ a ∂lineSites R, Site a ∧ a.1 = R := by
  refine ae_add_measure_iff.mpr ⟨(ae_map_iff (atLine_measurable R).aemeasurable
    (measurable_site.inter (measurableSet_eq_fun measurable_fst measurable_const))).mpr ?_,?_⟩
  · filter_upwards [centers_ae R] with s hs
    obtain ⟨hl,hu⟩ := hs
    have h : 0 ≤ s := by linarith
    exact ⟨⟨hR.le,by simp only [atLine,axis_norm,abs_of_nonneg h]; linarith,
      by simp only [atLine,axis_norm,abs_of_nonneg h]; linarith⟩,rfl⟩
  · rw [ae_dirac_iff]
    · exact ⟨⟨hR.le,by simp only [atLine,axis_norm,abs_neg,abs_of_pos hR]; linarith,
        by simp only [atLine,axis_norm,abs_neg,abs_of_pos hR]; linarith⟩,rfl⟩
    exact measurable_site.inter (measurableSet_eq_fun measurable_fst measurable_const)

theorem lineSites_charge (hR : 0 < R) : Integrable charge (lineSites R) ∧
    (∫ a, charge a ∂lineSites R) = 2*exp (R^2/2) := by
  have he : charge =ᵐ[lineSites R] fun _ => exp (R^2/2) := by
    filter_upwards [lineSites_support hR] with a ha
    rw [charge,ha.2]
  refine ⟨(integrable_const _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const,lineSites_mass hR,smul_eq_mul]

end Packets

end FengWangKac.Boltzmann
