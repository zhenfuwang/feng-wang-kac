import FengWangKac.BoltzmannHSUmCompact

/-! # A bounded slice in any prescribed positive time interval -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
theorem short_slice (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hs : γ^2 ≤ 4*Λ)
    (hp : 0 < p) (hq : p < q) (hG : 0 < G) (hN : 0 < N)
    (h : ∀ t ∈ Icc 0 T, Drift b γ p q G M (u t))
    (hX : 1 ≤ X) (hm : M ≤ X) (hX' : G+N+1/2 ≤ X^(q-p))
    (hτ : 0 ≤ τ) (ht : τ < T)
    (he : 1 + 2*p*G*Fisher.information (u 0) < p*(T-τ)*N) :
    ∃ s ∈ Ioc τ T, ∀ w, u s w ≤ X := by
  let F := fun r => Fisher.Center.diss b γ (u r)
  let J := fun t => p * (N*t - G*(∫ r in (0:ℝ)..t, F r))
  have hc : ContinuousOn F (Icc 0 T) := Fisher.Center.diss_continuous hu hb.folded hγ
  have hj (t) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt J (p*(1/2-(1/2+G*F t-N))) (Icc 0 T) t := by
    rw [show 1/2-(1/2+G*F t-N)=N*1-G*F t by ring]
    exact (((hasDerivWithinAt_id t (Icc 0 T)).const_mul N).sub
      ((Fisher.Center.primitive hc ht).const_mul G)).const_mul p
  have hn (t) (ht : t ∈ Icc 0 T) : J t ≤ p*(N*t) := by
    refine mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hG.le
      (intervalIntegral.integral_nonneg ht.1 ?_))) hp.le
    intro r hr
    exact Fisher.Center.diss_nonneg b γ (hu.slice _ ⟨hr.1,hr.2.trans ht.2⟩).density
  have hh : X^(-p) + p*(N*τ) < J T := by
    have hi : (∫ r in (0:ℝ)..T, F r) ≤ 2*Fisher.information (u 0) :=
      Fisher.Center.bound hu hb hγ hg hs (right_mem_Icc.mpr hu.time)
    unfold J
    have hx := Real.rpow_le_one_of_one_le_of_nonpos hX (neg_nonpos.mpr hp.le)
    linarith only [he,hx,mul_le_mul_of_nonneg_left hi (mul_pos hp hG).le]
  refine Late.bounded_slice hu hb.folded hγ hp (one_pos.trans_le hX)
    (by positivity) (X := p*(N*T))
    (fun t ht => (hn t ht).trans (by gcongr; exact ht.2)) (fun t ht h' =>
      (hn t ht).trans (by gcongr)) hh (by simp [J]) ht (fun t ht => ⟨_,hj t ht,?_⟩)
  intro v hv hx
  have hz := one_pos.trans_le (hX.trans hx)
  have hr := hX'.trans (Real.rpow_le_rpow (one_pos.le.trans hX) hx (sub_nonneg.mpr hq.le))
  have hi := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (u t v)^(1+p))
  rw [← Real.rpow_add hz,show q-p+(1+p) = 1+q by ring] at hi
  unfold F
  linarith only [hi,h t ht v hv (hm.trans hx)]

theorem uniform_slice (H : Balance γ₀ ν₀ σ k)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hY : 0 < Y) (f : Velocity → ℝ) (hr : 0 < r) :
    ∃ X > (0:ℝ), ∀ ⦃b' : Angular⦄ ⦃γ Λ T c C a A L : ℝ⦄
      ⦃u : ℝ → Velocity → ℝ⦄, Dominates b b' Y → VerySoft γ → γ₀ ≤ γ →
      Fisher.SphereGap (unfolded b') Λ → γ^2 ≤ 4*Λ →
      LogSolution b' γ u T c C a A L → u 0 = f →
      ∀ τ ≥ 0, τ+r ≤ T → ∃ s ∈ Ioc τ T, ∀ v, u s v ≤ X := by
  obtain ⟨p,hp,hu⟩ := exists_between H.ratio
  obtain ⟨q,hq,hq'⟩ := exists_between hu
  have hp' := (mul_pos H.positive H.exponent).trans hp
  obtain ⟨G,hG,M,hM,hd⟩ := drift H hp hq hq' hb hY f
  obtain ⟨N,hN,hn⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (eventually_gt_atTop ((1+2*p*G*Fisher.information f)/(p*r)))).exists
  obtain ⟨X,hX,hX'⟩ := ((eventually_ge_atTop M).and
    ((tendsto_rpow_atTop (sub_pos.mpr hq)).eventually (eventually_ge_atTop (G+N+1/2)))).exists
  refine ⟨X,one_pos.trans_le (hM.trans hX),?_⟩
  intro b' γ Λ T c C a A L u ho hγ he hg hs hu hi τ hτ hT
  obtain ⟨_,_,_,_,hb'⟩ := ho.power
  refine short_slice hu hb' hγ hg hs hp' hq hG hN (hd ho hγ he hg hs hu hi)
    (hM.trans hX) hX hX' hτ (by linarith) ?_
  rw [hi]
  exact ((div_lt_iff₀' (mul_pos hp' hr)).mp hn).trans_le
    (by gcongr; linarith only [hT])

end FengWangKac.Boltzmann.Continuation.Partial
