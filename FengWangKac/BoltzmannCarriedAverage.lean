import FengWangKac.BoltzmannTrialConditioning

/-! # Averaging the induction hypothesis without selecting measurable conditional profiles -/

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
variable {hf : PositiveDensity f} {g₁ : Velocity → ℝ} {g₂ : Pair → ℝ}
variable {B₁ B₂ B₃ κ₀ : ℝ} {r₀ r₁ r₂ r₃ : ℝ}
variable {N m₀ k₀ j₀ l₀ : ℕ} {U₁ : Configuration 1 → ℝ}
variable {Q : Configuration m₀ → ℝ}
variable {g₁' : Velocity → ℝ} {g₂' : Pair → ℝ}

theorem carried_average {P U D X H : Configuration 1 → ℝ} {M r l τ S T d x z : ℝ}
    (hm : Integrable P) (he : (∫ y, P y) = 1)
    (hu : Integrable (fun y => P y * U y) ∧ (∫ y, P y * U y) = T)
    (hd : Integrable D ∧ (∫ y, D y) = d)
    (hx : Integrable (fun y => P y * X y) ∧ (∫ y, P y * X y) = x)
    (hz : Integrable (fun y => P y * H y) ∧ (∫ y, P y * H y) = z)
    (hp : ∀ᵐ y ∂volume, 0 ≤ P y ∧ (P y = 0 → D y = 0) ∧ (0 < P y →
      ∃ q, D y = P y * q ∧ carriedCost M r l τ S (U y) q (X y) (H y))) :
    carriedCost M r l τ S T d x z := by
  have a₁ := hu.1.const_mul (fourthWeight l)
  have a₂ := hd.1.const_mul (l^2/4)
  have a₃ := hx.1.const_mul (2*M*r*l)
  have b₁ := hz.1.const_mul (3*M*r)
  have b₂ := hm.const_mul (M*fourthWeight l*τ+l*(2*M+256*S))
  have hh := integral_mono_ae ((a₁.add'' a₂).add'' a₃) (b₁.add'' b₂)
  rw [integral_add (a₁.add'' a₂) a₃,integral_add a₁ a₂,integral_add b₁ b₂] at hh
  simp only [integral_const_mul,hu.2,hd.2,hx.2,hz.2,he,mul_one] at hh
  apply hh
  filter_upwards [hp] with y hy
  rcases hy.1.eq_or_lt with h|h
  · simp [hy.2.1 h.symm,← h]
  obtain ⟨q,hq,hc⟩ := hy.2.2 h
  rw [hq]
  unfold carriedCost at hc
  linarith only [mul_le_mul_of_nonneg_left hc h.le]

def trialEstimate (W : Rate) (hf : PositiveDensity f) (M r l τ S : ℝ)
    (n : ℕ) (F : Configuration n → ℝ) :=
  ∀ a b, Profile F hf a b →
    carriedCost M r l τ S (trial W f n F) (gainPenalty W f a)
      (blockD F f 1) (totalEntropy F (tensorDensity f))

theorem Profile.average_carried (h : Profile F hf g₁ g₂) (hl : TrialLaw W F f)
    (hm : Measurable f) (hw : W.pair.Bounded K)
    (e : Fin 1 ⊕ Fin m₀ ≃ Fin n) (hn : 2 ≤ m₀)
    (ih : ∀ Q : Configuration m₀ → ℝ, TrialLaw W Q f → trialEstimate W hf M r l τ B m₀ Q) :
    carriedCost M r l τ B (trial W f n F) (nextPenalty W f g₁ g₂)
      (blockD F f 1 + pairExcess F f) (totalEntropy F (tensorDensity f) - blockD F f 1) := by
  let J := F ∘ joinBlocks e
  have hj := (h.particle.split hf e).left_pair
  refine carried_average (P := leftMarginal J)
    (U := fun x => trial W f m₀ (conditional J x))
    (X := fun x => blockD (conditional J x) f 1)
    (H := fun x => totalEntropy (conditional J x) (tensorDensity f))
    hj.integrable_left hj.mass (hl.condition_trial hf e hn)
    (h.section_penalty_integral hw hl.terms hm) (hl.condition_first hf e hn)
    (hl.condition_entropy hf e) ?_
  filter_upwards [hj.nonneg,h.section_penalty W e (by omega),hl.condition hf e hn]
    with x hx hp hq
  refine ⟨hx,hp.1,fun h₀ => ?_⟩
  have hn' := hq h₀
  obtain ⟨a,b,ha⟩ := profile_exists hn'.symmetric hn'.entropy hf hn
  exact ⟨_,hp.2 h₀ a b ha,ih _ hn' a b ha⟩

end FengWangKac.Boltzmann
