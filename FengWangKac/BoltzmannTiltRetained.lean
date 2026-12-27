import FengWangKac.BoltzmannTiltProfile

/-! # A reversible retained rate dominated by the second angular weight -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}
variable {u₀ : ℝ → Velocity → ℝ} {a₄ a₅ c₄ c₅ L₃ L₄ C₁ C₂ : ℝ}

/-- The retained rate agrees with the collision law for all large deflections. -/
def retainedKernel (b : Angular) (γ : ℝ) (z : ℝ × ℝ) :=
  profile γ |z.1| (arccos z.2) * b z.2

def retained (b : Angular) (γ : ℝ) : Rate :=
  isotropic (retainedKernel b γ) (by
    unfold retainedKernel profile
    simp_rw [← Real.norm_eq_abs]
    exact ((measurable_fst.norm.pow_const γ).min
      (measurable_fst.norm.mul (((measurable_arccos.comp measurable_snd).pow_const
        (3:ℕ)).const_mul 4))).mul (b.measurable.comp measurable_snd))
    (fun z => mul_nonneg (profile_nonneg _ (abs_nonneg _) (arccos_nonneg _)) (b.nonneg _))

theorem retained_eq (b : Angular) (γ : ℝ) (p : Pair) (σ : Direction) :
    retained b γ (p,σ) =
      profile γ (Boltzmann.speed p) (arccos (cosine p σ)) * b (cosine p σ) := by
  by_cases h : Boltzmann.speed p = 0
  · have hh : profile γ 0 (arccos (cosine p σ)) = 0 := by
      unfold profile
      rw [zero_mul,min_eq_right (Real.rpow_nonneg le_rfl _)]
    simp only [retained,isotropic,h,if_true,hh,zero_mul]
  simp only [retained,isotropic,h,if_false,retainedKernel,abs_of_nonneg (speed_nonneg _)]

theorem retained_axial (b : Angular) (γ : ℝ) : Axial (retained b γ) := by
  intro p σ
  rw [retained_eq,retained_eq,show cosine p (mirror (incoming p) σ) = cosine p σ
    from dot_mirror _ _]

theorem retained_le (b : Angular) (γ : ℝ) (z : Event) : retained b γ z ≤ full b γ z := by
  rcases z with ⟨p,σ⟩
  by_cases h : Boltzmann.speed p = 0
  · simp [retained,full,isotropic,h]
  rw [retained_eq,full_eq h]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (b.nonneg _)

theorem retained_large (b : Angular) (hγ : VerySoft γ) {z : Event}
    (hd : 1 ≤ deflection z) : retained b γ z = full b γ z := by
  rcases z with ⟨p,σ⟩
  by_cases h : Boltzmann.speed p = 0
  · simp [retained,full,isotropic,h]
  rw [retained_eq,full_eq h,profile_full hγ.1.le hγ.2 (speed_nonneg _)
    (arccos_nonneg _) (arccos_le_pi _) hd]

theorem retained_bound (b : Angular) (hγ : VerySoft γ) (p : Pair) (σ : Direction) :
    retained b γ (p,σ) ≤ 4 * powerWeight b 2 (dot (incoming p) σ) := by
  rw [retained_eq,powerWeight,rpow_two]
  refine (mul_le_mul_of_nonneg_right (profile_le hγ.1.le hγ.2 (speed_nonneg _)
    (arccos_nonneg _) (arccos_le_pi _)) (b.nonneg _)).trans ?_
  unfold cosine dot
  exact le_of_eq (by ring)

def capFrequency (b : Angular) := 4 * angleMoment b 2

theorem retained_bounded (hb : PowerAngles b₀ β ν₀ θ c C) (hγ : VerySoft γ) :
    (retained b₀ γ).pair.Bounded (capFrequency b₀) := by
  let W := retained b₀ γ
  have hu (p : Pair) := (hb.power_integrable hb.exponent.2 (incoming p)).const_mul 4
  have hi (p : Pair) : Integrable (fun σ => W (p,σ)) surface := by
    refine (hu p).mono' (W.measurable.comp measurable_prodMk_left).aestronglyMeasurable ?_
    filter_upwards with σ
    rw [Real.norm_of_nonneg (W.nonneg _)]
    exact retained_bound _ hγ p σ
  refine ⟨mul_nonneg (by norm_num) (angleMoment_nonneg _ _),hi,fun p => ?_⟩
  have he := integral_mono (hi p) (hu p) (retained_bound _ hγ p)
  rw [integral_const_mul,angleMoment_eq] at he
  exact he

end Tilt

end Matching

end FengWangKac.Boltzmann
