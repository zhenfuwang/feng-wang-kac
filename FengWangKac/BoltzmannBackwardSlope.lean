import FengWangKac.BoltzmannBackwardWeight

/-! # Controlling the growth rate of a large peak from terminal data -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Backward
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}

theorem pointwise (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hκ : 0 < κ) (he : γ + κ = -ν₀) (hj : κ < j₀) (hK : 0 < K)
    (f : Velocity → ℝ) (T : ℝ) :
    ∃ N, ∃ U > (0:ℝ), ∀ ⦃τ c C a A L : ℝ⦄ ⦃q : ℝ → Velocity → ℝ⦄,
      τ ≤ T → q 0 = f → LogSolution b γ q τ c C a A L →
      ∀ t ∈ Icc 0 τ, ∀ v, (∀ w, q t w ≤ q t v) → N ≤ q t v →
        (∀ r : ℝ, 0 < r → r ≤ 1 → Morrey.mass v r (q t) ≤ K*r^j₀) →
        softQ b γ (q t) v ≤ U * q t v := by
  have hκ' : κ < 3 := by linarith [hb.exponent.1,hγ.1]
  obtain ⟨R,U,h⟩ := cuts (moment 2 f) (Fisher.cubicCap f)
  obtain ⟨d,ε,hd',hε,hp,hc⟩ := Morrey.parameters hb.exponent.1 hb.lower_pos h.radius b γ κ
  obtain ⟨s₀,hs,hl⟩ := weighted hb hγ hg hd hj hK hε f T
  obtain ⟨N,hscale⟩ := Morrey.scale hκ hκ' hd' hs h.radius
  have hb' := b.second_pos
  refine ⟨N,2*(s₀/2)^γ*b.betaTwo,by positivity,?_⟩
  intro τ c C a A L q hT h0 hu t ht v hv hv' hm
  have hf := hu.slice t ht
  obtain ⟨r,hr,ha,ht',he'⟩ := hscale _ _ (bracket_ge_one v) (hf.density.pos v) hv'
  have hk : Expected volume (Relaxation.weight 2 (q t)) (moment 2 f) := by
    rw [← h0]
    exact ⟨Relaxation.weight_int hf (by decide : 0 < 2),
      (energy_conserved hf hu.initial (LongTime.moments hu hb.folded hγ ht)).le⟩
  have hB := Fisher.regular_cubic hu hb hγ hg hd ht
  rw [h0] at hB
  exact Morrey.peak h hγ hb hf hv hk hB hκ'.le he hε hp hc hs
    (hl hT h0 hu t ht v hm) hr ha ht' he'

theorem slope (hP : P.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hΛ : γ^2 ≤ 4*Λ)
    (hd : -2-γ < δ) (hu : δ ≤ 1) (ha : ν₀ < δ) (he : γ + κ = -ν₀)
    (hT : Growth (u T) m) (H : Scales κ δ m p₀ j₀ z₀ z₁) :
    ∃ N, ∃ U > (0:ℝ), ∀ ⦃τ c C a A L : ℝ⦄ ⦃q : ℝ → Velocity → ℝ⦄,
      τ ≤ T → q 0 = f → LogSolution b γ q τ c C a A L →
      ∀ M ≥ (1:ℝ), N ≤ M → ∀ t ∈ Icc 0 τ, T-t ≤ M^(-p₀) →
      ∀ v, (∀ w, q t w ≤ q t v) → M ≤ q t v → q t v ≤ 3*M →
        softQ b γ (q t) v ≤ U * q t v := by
  obtain ⟨K,hK,hm⟩ := uniform_mass hP hb hd hu ha hT H
  obtain ⟨N,U,hU,h⟩ := pointwise hb P.soft hg hΛ H.positive he H.fine hK f T
  refine ⟨N,U,hU,?_⟩
  intro τ c C a A L q hτ h0 hq M hM hN t ht htime v hv hv' hv''
  exact h hτ h0 hq t ht v hv (hN.trans hv') (hm hM ht.1 (ht.2.trans hτ) htime
    (hq.slice _ ht).density (hP.agreement hq h0 ht) (fun w => (hv w).trans hv'') v)

end Continuation.Backward
end FengWangKac.Boltzmann
