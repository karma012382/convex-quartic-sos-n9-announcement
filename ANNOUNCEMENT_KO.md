# 변수가 9개 이하인 볼록 동차 4차식은 제곱합이다 (v2.0.0 전체 증명·Lean·정수 증서 공개본)

Kangsu Kim (KΛRMA Research) · ORCID 0009-0003-3133-8151 · KARMA082@proton.me · 2026년 12월 31일

이 v2.0.0 판은 v1.0.0([doi:10.5281/zenodo.25831666](https://doi.org/10.5281/zenodo.25831666))에서 비밀 해시로 먼저 확정해 둔 **6변수 이하 Lean 4 + Nanoda 묶음**과 **7~9변수 증명문·정확 정수 증서 묶음**의 원문 전체 및 두 32바이트 비밀 난수를 함께 공개합니다.

**정리.** 실수 변수가 n ≤ 9개인 볼록 동차 4차식은 모두 이차 동차식들의 제곱합이다. 따라서 변수가 몇 개이든 볼록 동차 4차식을 9차원 이하의 부분공간에 제한하면 제곱합이 된다.

TheNitromeFan이 공개한 60변수 예 [5]와 합치면 최소 변수 경계 n₄는 다음을 만족한다.

**10 ≤ n₄ ≤ 60.**

## 포함 자료 및 검증 방법

- **n ≤ 6 (`n_le_6/`, `archives/convex-quartic-six-lean4.zip`):** Lean 4.37.1 + Mathlib 51모듈(표준 3공리), 독립 커널 Nanoda(38,815선언) 및 별도 AI 모델 내부 감사 통과. `cd n_le_6 && lake build`로 재현.
- **7 ≤ n ≤ 9 (`n_7_to_9/`, `archives/convex9_bundle_v1.zip`):** 통합 증명문 `PROOF.md` + 42,126칸 정확 정수 증서(부동소수 0). `python3 n_7_to_9/verify.py`로 약 1분 내 전수 재계산·검증(변조 대조 `--force-fail`).
- **v1.0.0 해시 개방 검증 (`verify_commitments.py`, `COMMITMENT_OPENING.json`):** `python3 verify_commitments.py` 실행 시 v1.0.0의 두 확정 해시(`n ≤ 6`: `216c5a309682c90c986fc4c85b8235c0b65ac287b0448d4a97b60e528e1f445e`, `7 ≤ n ≤ 9`: `14d7794150cbacd1928d0d55e22e7eb6f0febf0ef92cedbc66152f9c0b8d70d2`)와 바이트 단위 일치 확인.

AI 활용 고지. 증명 탐색, 정확 검산, Lean 4 형식화, 초안 작성에 대규모 언어 모델(Claude Opus, Gemini, GPT/Codex)을 사용했다. 연구를 지휘하고 모든 결과를 검토했으며 내용에 전적인 책임을 진다 (reviewed all results, and take full responsibility).
