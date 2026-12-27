import FengWangKac.BoltzmannPacketRing

/-! # The offset representation of the law on one scale -/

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

theorem density_shift (f : Velocity → ℝ) (hm : MeasurableSet H₁) (w : Velocity) :
    velocityLaw f ((fun v => w+v) ⁻¹' H₁) =
      ∫⁻ v in H₁, ENNReal.ofReal (f (v-w)) := by
  rw [velocityLaw,withDensity_apply _ (show MeasurableSet ((fun v => w+v) ⁻¹' H₁) from
    (measurePreserving_add_left volume w).measurable hm),
    ← (measurePreserving_add_left volume w).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft w) (fun v => ENNReal.ofReal (f (v-w))) H₁]
  simp only [add_sub_cancel_left]

theorem long_density [IsFiniteMeasure (velocityLaw f)] (hf : Measurable f)
    (hm : MeasurableSet H₁) (R : ℝ) :
    longLaw R (velocityLaw f) H₁ =
      ∫⁻ v in H₁, ∫⁻ s, ENNReal.ofReal (f (v-axis s)) ∂centers R := by
  rw [longLaw,Measure.map_apply long_meas hm,Measure.prod_apply_symm (long_meas hm),
    lintegral_lintegral_swap]
  · exact lintegral_congr fun s => density_shift f hm (axis s)
  · exact (hf.comp (measurable_fst.sub (continuous_axis.measurable.comp
      measurable_snd))).ennreal_ofReal.aemeasurable

theorem ring_law (hB : 1 ≤ B) (hε : 0 < ε) (hR : 0 < R) :
    velocityLaw (ringProfile B ε R) = current (offset B ε R) R := by
  haveI : IsFiniteMeasure (velocityLaw (offsetDensity B ε R)) :=
    offset_finite (zero_le_one.trans hB) hε hR
  have he (v : Velocity) : ENNReal.ofReal (ringProfile B ε R v) =
      (∫⁻ s, ENNReal.ofReal (offsetDensity B ε R (v-axis s)) ∂centers R) +
        ENNReal.ofReal (offsetDensity B ε R (v-axis (-R))) := by
    rw [ring_eval hB hR,ENNReal.ofReal_add
      (integral_nonneg fun _ => (offset_pos hε hR B _).le) (offset_pos hε hR B _).le,
      ofReal_integral_eq_lintegral_ofReal (line_integrable hB hR ε v)
        (ae_of_all _ fun _ => (offset_pos hε hR B _).le)]
  ext S hS
  rw [velocityLaw,withDensity_apply _ hS,current,Measure.add_apply,offset,
    long_density (offset_meas B ε R) hS,shortLaw,Measure.map_apply (short_meas R) hS,
    show shortPoint R = (fun v => axis (-R)+v) from rfl,density_shift _ hS]
  simp_rw [he]
  apply lintegral_add_right
  exact ((offset_meas B ε R).comp (measurable_id.sub measurable_const)).ennreal_ofReal

end Packets

end FengWangKac.Boltzmann
