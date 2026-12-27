import FengWangKac.BoltzmannWeakCurvature
import FengWangKac.BoltzmannGoodCut

/-! # The angularly compensated weak form for Maxwell molecules -/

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
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

def weakAngle (b : Angular) (ψ : Velocity → ℝ) (p : Pair) (σ : Direction) :=
  b (dot (incoming p) σ) * mirrorSum (pairSum ψ) p σ

/-- The factor includes both the pair symmetrization and the axial average. -/
def weakPair (b : Angular) (ψ : Velocity → ℝ) (p : Pair) :=
  (1/4:ℝ) * ∫ σ, weakAngle b ψ p σ ∂surface

def weakRate (b : Angular) (μ : Measure Velocity) (ψ : Velocity → ℝ) :=
  ∫ p, weakPair b ψ p ∂μ.prod μ

theorem measurable_mirror_axis :
    Measurable (fun z : Event => mirror (incoming z.1) z.2) := by
  apply Measurable.subtype_mk
  change Measurable (fun z : Event => (mirror (incoming z.1) z.2 : Velocity))
  simp_rw [mirror_vec]
  exact ((measurable_const.mul measurable_cosine).smul
    (measurable_subtype_coe.comp (measurable_incoming.comp measurable_fst))).sub
    (measurable_subtype_coe.comp measurable_snd)

theorem weakAngle_measurable (b : Angular) (hc : Continuous ψ) :
    Measurable (Function.uncurry (weakAngle b ψ)) := by
  have hh : Measurable (pairSum ψ) :=
    (hc.measurable.comp measurable_fst).add (hc.measurable.comp measurable_snd)
  have hp : Measurable (fun z : Event => pairSum ψ z.1) := hh.comp measurable_fst
  have ho := continuous_outgoing.measurable
  have hm := ho.comp (measurable_fst.prodMk measurable_mirror_axis)
  exact (b.measurable.comp measurable_cosine).mul
    (((hh.comp ho).sub hp).add ((hh.comp hm).sub hp))

theorem weakPair_measurable (b : Angular) (hc : Continuous ψ) :
    Measurable (weakPair b ψ) :=
  measurable_const.mul (weakAngle_measurable b hc).stronglyMeasurable.integral_prod_right'.measurable

theorem Curvature.angular_domination (h : Curvature ψ A) (hd : ContDiff ℝ 2 ψ)
    (hb : b.Folded) (p : Pair) (σ : Direction) (hx : 0 ≤ s)
    (hy : s ≤ b (dot (incoming p) σ)) :
    ‖s*mirrorSum (pairSum ψ) p σ‖ ≤ 3*A*speed p^2*((1-dot (incoming p) σ^2)*s) := by
  rcases hx.eq_or_lt with hz|hz
  · simp [← hz]
  have hg := gap_le_second (hb _ (hz.trans_le hy).ne').1
  have hA := (norm_nonneg (fderiv ℝ (fderiv ℝ ψ) 0)).trans (h 0)
  rw [norm_mul,Real.norm_of_nonneg hx,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((h.mirror hd p σ).trans
    (mul_le_mul_of_nonneg_left hg (by positivity))) hx).trans_eq ?_
  ring

theorem Curvature.weakAngle (h : Curvature ψ A) (hd : ContDiff ℝ 2 ψ)
    (hb : b.Folded) (p : Pair) (σ : Direction) :
    ‖Boltzmann.weakAngle b ψ p σ‖ ≤ 3*A*speed p^2*secondWeight b (dot (incoming p) σ) :=
  h.angular_domination hd hb p σ (b.nonneg _) le_rfl

theorem Curvature.angle_integrable (h : Curvature ψ A) (hd : ContDiff ℝ 2 ψ)
    (hb : b.Folded) (p : Pair) : Integrable (Boltzmann.weakAngle b ψ p) surface :=
  ((b.second_integrable (incoming p)).const_mul _).mono'
    ((weakAngle_measurable b hd.continuous).comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ (h.weakAngle hd hb p))

theorem Curvature.angle_difference (h : Curvature ψ A) (hd : ContDiff ℝ 2 ψ)
    (hb : b.Folded) (hle : ∀ s, b₁ s ≤ b s) (p : Pair) (σ : Direction) :
    ‖Boltzmann.weakAngle b ψ p σ-Boltzmann.weakAngle b₁ ψ p σ‖ ≤ 3*A*speed p^2*
      (secondWeight b (dot (incoming p) σ)-secondWeight b₁ (dot (incoming p) σ)) := by
  rw [Boltzmann.weakAngle,Boltzmann.weakAngle,← sub_mul,secondWeight,secondWeight,← mul_sub]
  exact h.angular_domination hd hb p σ (sub_nonneg.mpr (hle _))
    (sub_le_self _ (b₁.nonneg _))

end FengWangKac.Boltzmann
