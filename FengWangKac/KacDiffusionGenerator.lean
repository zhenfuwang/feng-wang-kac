import FengWangKac.KacDiffusionTrace

/-!
# The Itô operator of the conservative system

Each unordered pair has three independent noise columns. Each column
moves the two particles in opposite directions. The Itô operator uses
the ordinary second derivative with the columns frozen at the observation
point. It agrees with the divergence-form generator off the collision
diagonals and hence almost everywhere for every density.
-/

noncomputable section
open MeasureTheory Finset
open scoped ContDiff

namespace FengWangKac.KacDiffusion

variable {N : ℕ} {φ : Configuration N → ℝ} {V : Configuration N} {i j : Fin N}

/-- The deterministic part of the particle system, in particle coordinates. -/
def systemDrift (V : Configuration N) (i : Fin N) : Velocity :=
  (2 / (N:ℝ)) • ∑ j ∈ univ.erase i, drift (V i - V j)

/-- The k-th noise for the unordered pair i < j. -/
def column (V : Configuration N) (i j : Fin N) (k : Fin 3) : Configuration N :=
  increment i j (pairNoise N (V i - V j) k)

theorem column_apply (V : Configuration N) (i j : Fin N) (k : Fin 3) (a : Fin N) :
    column V i j k a =
      (if a = i then pairNoise N (V i - V j) k else 0) -
      (if a = j then pairNoise N (V j - V i) k else 0) := by
  have hinj (b : Fin N) (p : Velocity) :
      injectionAt b p a = if a = b then p else 0 := by
    by_cases hab : a = b <;> simp [injectionAt,hab]
  rw [← sub_eq_zero.mp ((pair_momentum N (V i) (V j)).2 k),column,increment,
    ContinuousLinearMap.sub_apply,Pi.sub_apply,hinj,hinj]

private theorem sum_unordered (g : Fin N → Fin N → Configuration N) :
    (∑ i, ∑ j ∈ Ioi i, (g i j + g j i)) = ∑ i, ∑ j ∈ univ.erase i, g i j := by
  have h₁ (i : Fin N) : Ioi i = univ.filter (i < ·) := by ext; simp
  have h₂ (i : Fin N) : univ.erase i = univ.filter (· ≠ i) := by ext; simp
  simp only [h₁,h₂,sum_add_distrib,sum_filter]
  rw [sum_comm (f := fun i j => if i < j then g j i else 0),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.not_gt,h.ne.symm]
  · simp [h]
  · simp [h,h.not_gt,h.ne]

theorem systemDrift_eq (V : Configuration N) :
    systemDrift V = ∑ i, ∑ j ∈ Ioi i, increment i j (pairDrift N (V i - V j)) := by
  let g (i j : Fin N) := injectionAt i (pairDrift N (V i - V j))
  have he (i j : Fin N) : increment i j (pairDrift N (V i - V j)) = g i j + g j i := by
    have hp := eq_neg_of_add_eq_zero_left (pair_momentum N (V j) (V i)).1
    simp only [g,hp,increment,ContinuousLinearMap.sub_apply,map_neg]
    exact sub_eq_add_neg _ _
  simp_rw [he]
  rw [sum_unordered]
  have hx (i : Fin N) : (∑ j ∈ univ.erase i, g i j) = injectionAt i (systemDrift V i) := by
    simp only [g,systemDrift,pairDrift,smul_sum,map_sum]
  simp_rw [hx]
  funext a
  rw [sum_apply,sum_eq_single a]
  · simp [injectionAt]
  · intro b _ hb
    simp [injectionAt,hb.symm]
  · simp

def second (φ : Configuration N → ℝ) (V U : Configuration N) :=
  fderiv ℝ (fderiv ℝ φ) V U U

theorem second_smul (φ : Configuration N → ℝ) (V U : Configuration N) (c : ℝ) :
    second φ V (c • U) = c ^ 2 * second φ V U := by
  simp only [second,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,sq,mul_assoc]

/-- The first and second order terms of the Itô operator. -/
def generator (φ : Configuration N → ℝ) (V : Configuration N) :=
  fderiv ℝ φ V (systemDrift V) +
    (1/2:ℝ) * ∑ i, ∑ j ∈ Ioi i, ∑ k, second φ V (column V i j k)

theorem pair_generator (hφ : ContDiff ℝ ∞ φ) (hv : V i ≠ V j) :
    fderiv ℝ φ V (increment i j (pairDrift N (V i - V j))) +
      (1/2:ℝ) * (∑ k, second φ V (column V i j k)) =
    (particleDivergence (kacPairFlux φ i j) i V -
      particleDivergence (kacPairFlux φ i j) j V) / N := by
  rw [divergence_pair hφ hv]
  simp only [column,pairNoise,pairDrift,map_smul,smul_eq_mul,second_smul,scale_square,
    ← mul_sum]
  unfold second
  ring

theorem generator_eq_of_distinct (hφ : ContDiff ℝ ∞ φ)
    (hv : ∀ i j : Fin N, i < j → V i ≠ V j) :
    generator φ V = kacGenerator φ V := by
  rw [generator,systemDrift_eq,kacGenerator,map_sum,mul_sum,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum,mul_sum,← sum_add_distrib,sum_div]
  exact sum_congr rfl fun j hj => pair_generator hφ (hv _ _ (mem_Ioi.mp hj))

theorem generator_eq (hφ : ContDiff ℝ ∞ φ) (hv : Function.Injective V) :
    generator φ V = kacGenerator φ V :=
  generator_eq_of_distinct hφ fun _ _ hij => hv.ne hij.ne

theorem generator_eq_ae (hφ : ContDiff ℝ ∞ φ) :
    generator φ =ᵐ[volume] kacGenerator φ := by
  have hd : ∀ᵐ V : Configuration N ∂volume, ∀ i j : Fin N, i < j → V i ≠ V j := by
    simp only [ae_all_iff]
    exact fun i j hij => ae_velocities_ne hij.ne
  filter_upwards [hd] with V hV
  exact generator_eq_of_distinct hφ hV

/-- The time-integrated forward equation associated to the columns and
drift. Both the spatial and temporal integrability statements are included. -/
def ItoIdentity (F : ℝ → Configuration N → ℝ) : Prop :=
  ∀ φ : Configuration N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ t : ℝ, 0 ≤ t →
      (∀ᵐ s ∂volume.restrict (Set.Icc 0 t), Integrable (fun V => generator φ V * F s V)) ∧
      IntervalIntegrable (fun s => ∫ V, generator φ V * F s V) volume 0 t ∧
      (∫ V, φ V * F t V) =
        (∫ V, φ V * F 0 V) + ∫ s in (0 : ℝ)..t, ∫ V, generator φ V * F s V

/-- For probability densities this forward equation is exactly the weak
master equation. It requires no assumptions about the density on diagonals. -/
theorem weak_iff_ito {F : ℝ → Configuration N → ℝ}
    (hn : ∀ t, 0 ≤ t → ∀ᵐ V ∂volume, 0 ≤ F t V)
    (hm : ∀ t, 0 ≤ t → (∫ V, F t V) = 1) : IsWeakKacSolution F ↔ ItoIdentity F := by
  have he {φ : Configuration N → ℝ} (hφ : ContDiff ℝ ∞ φ) (s : ℝ) :
      (fun V => generator φ V * F s V) =ᵐ[volume] (fun V => kacGenerator φ V * F s V) :=
    (generator_eq_ae hφ).mul (Filter.EventuallyEq.refl _ _)
  have hi {φ : Configuration N → ℝ} (hφ : ContDiff ℝ ∞ φ) (s : ℝ) :
      (∫ V, generator φ V * F s V) = ∫ V, kacGenerator φ V * F s V :=
    integral_congr_ae (he hφ s)
  constructor
  · intro h φ hφ hk t ht
    simp_rw [integrable_congr (he hφ _),hi hφ]
    exact h.weak φ hφ hk t ht
  · intro h
    refine ⟨hn,hm,fun φ hφ hk t ht => ?_⟩
    simp_rw [← integrable_congr (he hφ _),← hi hφ]
    exact h φ hφ hk t ht

end FengWangKac.KacDiffusion
