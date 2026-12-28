import FengWangKac.BoltzmannAppendixCeiling

/-! # Closing the Gaussian upper estimate on each stopped regularized orbit -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

variable {b₀ : Angular}

def Budget (s : ℝ) (u : ℝ → Velocity → ℝ) (T K : ℝ) :=
  Below (fun t => profile s (u t)) (fun t => weightedMass s (u t)) T K

theorem Orbit.mass_step (h : Orbit b γ u T s) (hb : b.Folded)
    (hdom : angleMeasure b ≤ angleMeasure b₀) (hB : 0 ≤ B)
    (hs : Small b₀ γ K s) (he : Budget s u T K) :
    weightedMass s (u T) ≤ exp (growthRate b₀ γ B * T) * weightedMass s (u 0) := by
  refine scalar_growth h.mass_continuous (fun _ ht => h.mass_derivative ht)
    (fun t ht => ?_) (right_mem_Icc.mpr h.time)
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨hk,hm⟩ := he _ ht'
  have hn : 0 ≤ weightedMass s (u t) :=
    integral_nonneg fun v => (h.profile_pos _ ht' v).le
  exact (h.mass_bound hb hdom ht' hk).trans ((mul_le_mul_of_nonneg_left
    (hs.mass h.parameter.le hB hm) hn).trans_eq (mul_comm _ _))

theorem Orbit.height_step (h : Orbit b γ u T s) (hb : b.Folded)
    (hdom : angleMeasure b ≤ angleMeasure b₀) (hB : ∀ r ∈ Icc (0:ℝ) T, ∀ v, u r v ≤ B)
    (hs : Small b₀ γ K s) (he : Budget s u T K) (ha : 0 ≤ A)
    (hi : ∀ v, profile s (u 0) v ≤ A) (v : Velocity) :
    profile s (u T) v ≤ exp (growthRate b₀ γ B * T) * A := by
  obtain ⟨D,hD,hf⟩ := h.uniform_tail
  have h₀ := left_mem_Icc.mpr h.time
  have hp := (h.positive h₀ 0).le.trans (hB _ h₀ _)
  refine maximum_growth (u := fun t => profile s (u t)) h.profile_joint (fun _ ht => h.profile_derivative ht)
    (fun t ht w hw => ?_) (growthRate_nonneg _ _ hp) ha hi hD hf (right_mem_Icc.mpr h.time) v
  have ht' := Ioc_subset_Icc_self ht
  obtain ⟨hk,hm⟩ := he _ ht'
  exact (h.upper_contact hb hdom ht' (hB _ ht') hk hw).trans_lt
    ((mul_lt_mul_of_pos_left (hs.height h.parameter.le B hm) (h.profile_pos _ ht' w)).trans_eq
      (mul_comm _ _))

theorem Orbit.budget (h : Orbit b γ u T s) (hb : b.Folded)
    (hdom : angleMeasure b ≤ angleMeasure b₀) (hB : ∀ r ∈ Icc (0:ℝ) T, ∀ v, u r v ≤ B)
    (ha : 0 < A) (hi : ∀ v, profile s (u 0) v ≤ A) (hm : weightedMass s (u 0) ≤ A)
    (ht : T ≤ T₀) (hs : Small b₀ γ (ceiling b₀ γ B T₀ A) s) :
    Budget s u T (ceiling b₀ γ B T₀ A) := by
  obtain ⟨D,hD,hf⟩ := h.uniform_tail
  have h₀ := left_mem_Icc.mpr h.time
  have hp := (h.positive h₀ 0).le.trans (hB _ h₀ _)
  have hk := ceiling_initial hp ha (h.time.trans ht) b₀ γ
  refine simultaneous (u := fun t => profile s (u t)) (ha.trans hk) h.profile_joint h.mass_continuous
    (fun v => (hi v).trans_lt hk) (hm.trans_lt hk) hD hf ?_
  intro r hr he
  have hx := h.restrict (Ioc_subset_Icc_self hr)
  have hy := below_ceiling hp ha (hr.2.trans ht) b₀ γ
  refine ⟨fun v => (hx.height_step hb hdom
    (fun _ ht' => hB _ (Icc_subset_Icc_right hr.2 ht')) hs he ha.le hi v).trans_lt hy,?_⟩
  exact (hx.mass_step hb hdom hp hs he).trans_lt
    ((mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans_lt hy)

end Regularized
end Appendix

end FengWangKac.Boltzmann
